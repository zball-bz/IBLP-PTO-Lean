import ZThree.TraceAppend

/-! Recording and retrieving a positive endpoint request.
Interior requests are tested at the same literal smaller endpoint
irrespective of the surrounding bound. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {v : Generic W K P} {θ : Query} {c r L : Obj D} {k : (digits D t).N}
noncomputable section
open scoped Classical

def Requested (v : Generic W K P) (G : Obj D) (θ : Query) (c d : Obj D)
    (k : (A).N) (u : Obj D) :=
  Offered t d k u ∧ v.marking (G:=G) θ (replaceAt (top D) c (cutAt t d k)) (cutSlot t d k) u

def Paid (v : Generic W K P) (G : Obj D) (θ : Query) (c r L : Obj D) :=
  ∀ j x, At L j x → mem j r ∧ v.marking (G:=G) θ c j x

def invoice (L d : Obj D) (k : (A).N) (u : Obj D) :=
  if cutAt t d k=top D then adj L (pair (cutSlot t d k) u) else L

variable {t}

theorem Paid.trace (e : Encoded w) :
    Paid v G θ c r (calls w) ↔ Defends v G θ c r w := by
  have q : w=pair (fstOf w) (calls w) := by
    conv => lhs;rw [e]
    conv => rhs;arg 1;rw [e]
    rw [traceCode,fst_pair]
  exact (defends_pair (a:=fstOf w)).symm.trans
    (Iff.of_eq (congrArg (Defends v G θ c r) q.symm))

theorem empty_paid (v : Generic W K P) (G : Obj D) (θ : Query) (c r : Obj D) :
    Paid v G θ c r (top D) := fun _ _ q => (nat_zero _ q).elim

theorem Call.requested (e : Call t v G θ L d k u) (m : Paid v G θ c r L) :
    Requested t v G θ c d k u := by
  refine ⟨e.1,?_⟩
  rcases e.2 with ⟨h,a⟩|⟨h,a⟩
  · rw [h,replaced]
    exact (m _ _ a).2
  rw [retained h];exact a

theorem Call.weaken (e : Call t v G θ L d k u) (m : Sub L w) :
    Call t v G θ w d k u :=
  ⟨e.1,e.2.imp (fun y => ⟨y.1,m _ y.2⟩) id⟩

theorem invoice_sub (L d : Obj D) (k : (A).N) (u : Obj D) : Sub L (invoice t L d k u) := by
  unfold invoice
  split
  · exact fun _ m => (mem_adj _ _ _).mpr (.inl m)
  exact .refl _

theorem Requested.record (e : Requested t v G θ c d k u) (L : Obj D) :
    Call t v G θ (invoice t L d k u) d k u := by
  refine ⟨e.1,?_⟩
  unfold invoice
  split
  · rename_i h
    exact .inl ⟨h,(mem_adj _ _ _).mpr (.inr rfl)⟩
  rename_i h
  exact .inr ⟨h,by simpa only [retained h] using e.2⟩

theorem Requested.paid (e : Requested t v G θ c d k u) (a : Visible t v c r d)
    (h : Paid v G θ c r L) : Paid v G θ c r (invoice t L d k u) := by
  unfold invoice
  split
  · rename_i w
    intro j x y
    rcases (mem_adj _ _ _).mp y with p|p
    · exact h _ _ p
    obtain ⟨rfl,rfl⟩ := pair_injective p
    have m := e.2
    rw [w,replaced] at m
    exact ⟨(a.room _ e.1.gate.cut).2 w,m⟩
  exact h

theorem Requested.below (e : Requested t v G θ c d k u) (a : Visible t v c r d)
    (m : before d c) : before u c := by
  have h := e.2.facts.2.2.1
  by_cases q : cutAt t d k=top D
  · rwa [q,replaced] at h
  rw [retained q] at h
  exact trans h (trans (a.board.pos_lt e.1.gate.cut) m)

end
#print axioms Requested.paid
#print axioms Requested.below
end GapStudy.ThreeSort.Local.Obj.Lab
