import ZThree.TraceInvariant

/-! Introduction and projection for the concrete finite-trace
equation. The invariant is allowed to pass to an already won
state. Its set of supporting parameters must be in the scope. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {Q : Obj D → Prop}

structure Defense (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D)
    (θ : Query) (c r : Obj D) (Q : Obj D → Prop) : Prop where
  supported : v.Supported (OneArg D) Q
  legal : ∀ x, before x c → Q x → Visible t v c r x
  good : ∀ x, before x c → Q x → Good t G x
  answers : ∀ x, before x c → Q x → ∀ k u, Requested t v G θ c x k u →
    Answerable t v c r x k u
  advances : ∀ x, before x c → Q x → ∀ k u y, Requested t v G θ c x k u →
    before y c → Update t v c r x k u y → Q y ∨ Win v G θ c r y

theorem Defense.establish (p : Defense t v G θ c r Q) (e : Plays t H v θ)
    (b : Workspace v c) (j : Here r) (w : before d c) (h : Q d) : Win v G θ c r d := by
  refine ⟨b.present,(e.read b.present b.selected j w).mpr ⟨p.legal _ w h,?_⟩⟩
  rintro ⟨y,k,l,m⟩
  have z : v.Supported (OneArg D) (fun x => Q x ∨ Win v G θ c r x) :=
    p.supported.or ((v.gamma H θ (Mark.const b.present)
      (Mark.const (Scope.down H.numbers.omega j)) (Mark.id W)).congr fun _ _ =>
        ⟨fun q => ⟨b.present,q⟩,fun r => r.marking⟩)
  refine at_failure H l m b k z ?_ ?_ ?_ (.inl h)
  · exact fun _ a q => q.elim (p.good _ a) (fun h => h.good e)
  · rintro x a (q|q) f u t
    · exact p.answers _ a q _ _ t
    obtain ⟨w,h,r⟩ := q.next e t
    exact ⟨_,(actual_part b.present b.selected.allowed).mpr h,r⟩
  rintro x a (q|q) f u y t k r
  · exact p.advances _ a q _ _ _ t k r
  exact .inr (q.after e t k r)

theorem defense_direct (e : Plays t H v θ)
    (b : Workspace v c) (j : Here r) (w : before d c) (h : Q d)
    (a : v.Supported (OneArg D) Q)
    (s : ∀ x, before x c → Q x → Visible t v c r x)
    (g : ∀ x, before x c → Q x → Good t G x)
    (n : ∀ x, before x c → Q x → ∀ k u, Requested t v G θ c x k u →
      Answerable t v c r x k u)
    (p : ∀ x, before x c → Q x → ∀ k u y, Requested t v G θ c x k u →
      before y c → Update t v c r x k u y → Q y) :
    Win v G θ c r d :=
  Defense.establish ⟨a,s,g,n,fun _ f q _ _ _ u k l => .inl (p _ f q _ _ _ u k l)⟩ e b j w h

#print axioms Defense.establish
#print axioms defense_direct
end GapStudy.ThreeSort.Local.Obj.Lab
