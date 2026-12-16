import ZThree.LabUpdate
import PanelA.Carry

/-! Strong induction on all numbers of the selected model, for
a supported predicate with ground set parameters. -/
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

variable {v : Generic W K P} {φ : Query}

theorem num_lt (i j : (A).N) : mem (natObj D i) (natObj D j) ↔ i < j :=
  nat_lt D i j

theorem num_le (i j : (A).N) : mem (natObj D i) (natObj D (j+1)) ↔ i ≤ j :=
  (num_lt t i (j+1)).trans Arith.Moves.lt_succ

theorem strong_supported {Q : (A).N → Prop}
    (e : v.Supported (OneArg D) (fun x => Q (digit x)))
    (s : ∀ i : (A).N, (∀ j, j < i → Q j) → Q i) : ∀ i, Q i := by
  have p := v.force.data.numbers.omega
  have h : ∀ x : Obj D, Here x → Q (digit x) := by
    refine e.induct p (fun _ _ _ _ a b => Plain.mem a b) (well_mem p) ?_
    intro x m ih
    obtain ⟨i,rfl⟩ := (numbers _).mp m
    rw [digit_num]
    exact s _ fun j l => by
      have g := ih _ (nat_mem D j) ((num_lt (D:=D) t j i).mpr l)
      exact Eq.mp (congrArg Q (digit_num D j)) g
  exact fun i => by
    have k := h _ (nat_mem D i)
    exact Eq.mp (congrArg Q (digit_num D i)) k

theorem number_rule {Q : Generic W K P → Query → X → (A).N → Prop} {u : X}
    (a : Active W τ u)
    (d : Statement H (extra τ) (fun v φ _ z => Q v φ z.1 (digit z.2)))
    (s : ∀ i : (A).N, (∀ j, j < i → Q v φ u j) → Q v φ u i) : ∀ i, Q v φ u i :=
  strong_supported t ((d.supported v φ (Mark.const H.numbers.zero)).comp
    ((Subst.constant a _).bind (Mark.id W))) s

theorem number_ground [_root_.Countable M.R] [_root_.Countable M.F]
    {Q : X → (A).N → Prop} {u : X} (a : Active W τ u)
    (d : Ground H (extra τ) (fun z => Q z.1 (digit z.2)))
    (s : ∀ i : (A).N, (∀ j, j < i → Q u j) → Q u i) : ∀ i, Q u i := by
  obtain ⟨v,_⟩ := H.force.filter H.force.empty
  exact number_rule t (Q:=fun _ _ => Q) (v:=v) (φ:=.eq 0 0) a d s

#print axioms number_rule
#print axioms number_ground
theorem numeric1 [_root_.Countable M.R] [_root_.Countable M.F] (H : Gauge W K P G)
    {Q : Obj D → (A).N → Prop} {a1 : Obj D}
    (h1 : W.has a1)
    (e : Ground H (extra (OneArg D))
      (fun z => Q z.1 (digit z.2)))
    (s : ∀ i : (A).N, (∀ j, j < i → Q a1 j) → Q a1 i) :
    ∀ i, Q a1 i :=
  number_ground t (Q:=fun z i => Q z i)
    (Active.one h1) e s

theorem numeric2 [_root_.Countable M.R] [_root_.Countable M.F] (H : Gauge W K P G)
    {Q : Obj D → Obj D → (A).N → Prop} {a1 a2 : Obj D}
    (h1 : W.has a1) (h2 : W.has a2)
    (e : Ground H (extra (extra (OneArg D)))
      (fun z => Q z.1.1 z.1.2 (digit z.2)))
    (s : ∀ i : (A).N, (∀ j, j < i → Q a1 a2 j) → Q a1 a2 i) :
    ∀ i, Q a1 a2 i :=
  number_ground t (Q:=fun z i => Q z.1 z.2 i)
    ((Active.one h1).extra h2) e s

theorem numeric3 [_root_.Countable M.R] [_root_.Countable M.F] (H : Gauge W K P G)
    {Q : Obj D → Obj D → Obj D → (A).N → Prop} {a1 a2 a3 : Obj D}
    (h1 : W.has a1) (h2 : W.has a2) (h3 : W.has a3)
    (e : Ground H (extra (extra (extra (OneArg D))))
      (fun z => Q z.1.1.1 z.1.1.2 z.1.2 (digit z.2)))
    (s : ∀ i : (A).N, (∀ j, j < i → Q a1 a2 a3 j) → Q a1 a2 a3 i) :
    ∀ i, Q a1 a2 a3 i :=
  number_ground t (Q:=fun z i => Q z.1.1 z.1.2 z.2 i)
    (((Active.one h1).extra h2).extra h3) e s

theorem numeric4 [_root_.Countable M.R] [_root_.Countable M.F] (H : Gauge W K P G)
    {Q : Obj D → Obj D → Obj D → Obj D → (A).N → Prop} {a1 a2 a3 a4 : Obj D}
    (h1 : W.has a1) (h2 : W.has a2) (h3 : W.has a3) (h4 : W.has a4)
    (e : Ground H (extra (extra (extra (extra (OneArg D)))))
      (fun z => Q z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 (digit z.2)))
    (s : ∀ i : (A).N, (∀ j, j < i → Q a1 a2 a3 a4 j) → Q a1 a2 a3 a4 i) :
    ∀ i, Q a1 a2 a3 a4 i :=
  number_ground t (Q:=fun z i => Q z.1.1.1 z.1.1.2 z.1.2 z.2 i)
    ((((Active.one h1).extra h2).extra h3).extra h4) e s

theorem numeric5 [_root_.Countable M.R] [_root_.Countable M.F] (H : Gauge W K P G)
    {Q : Obj D → Obj D → Obj D → Obj D → Obj D → (A).N → Prop} {a1 a2 a3 a4 a5 : Obj D}
    (h1 : W.has a1) (h2 : W.has a2) (h3 : W.has a3) (h4 : W.has a4) (h5 : W.has a5)
    (e : Ground H (extra (extra (extra (extra (extra (OneArg D))))))
      (fun z => Q z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 (digit z.2)))
    (s : ∀ i : (A).N, (∀ j, j < i → Q a1 a2 a3 a4 a5 j) → Q a1 a2 a3 a4 a5 i) :
    ∀ i, Q a1 a2 a3 a4 a5 i :=
  number_ground t (Q:=fun z i => Q z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2 i)
    (((((Active.one h1).extra h2).extra h3).extra h4).extra h5) e s

theorem numeric6 [_root_.Countable M.R] [_root_.Countable M.F] (H : Gauge W K P G)
    {Q : Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → (A).N → Prop} {a1 a2 a3 a4 a5 a6 : Obj D}
    (h1 : W.has a1) (h2 : W.has a2) (h3 : W.has a3) (h4 : W.has a4) (h5 : W.has a5) (h6 : W.has a6)
    (e : Ground H (extra (extra (extra (extra (extra (extra (OneArg D)))))))
      (fun z => Q z.1.1.1.1.1.1 z.1.1.1.1.1.2 z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 (digit z.2)))
    (s : ∀ i : (A).N, (∀ j, j < i → Q a1 a2 a3 a4 a5 a6 j) → Q a1 a2 a3 a4 a5 a6 i) :
    ∀ i, Q a1 a2 a3 a4 a5 a6 i :=
  number_ground t (Q:=fun z i => Q z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 z.2 i)
    ((((((Active.one h1).extra h2).extra h3).extra h4).extra h5).extra h6) e s

theorem numeric7 [_root_.Countable M.R] [_root_.Countable M.F] (H : Gauge W K P G)
    {Q : Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → (A).N → Prop} {a1 a2 a3 a4 a5 a6 a7 : Obj D}
    (h1 : W.has a1) (h2 : W.has a2) (h3 : W.has a3) (h4 : W.has a4) (h5 : W.has a5) (h6 : W.has a6) (h7 : W.has a7)
    (e : Ground H (extra (extra (extra (extra (extra (extra (extra (OneArg D))))))))
      (fun z => Q z.1.1.1.1.1.1.1 z.1.1.1.1.1.1.2 z.1.1.1.1.1.2 z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 (digit z.2)))
    (s : ∀ i : (A).N, (∀ j, j < i → Q a1 a2 a3 a4 a5 a6 a7 j) → Q a1 a2 a3 a4 a5 a6 a7 i) :
    ∀ i, Q a1 a2 a3 a4 a5 a6 a7 i :=
  number_ground t (Q:=fun z i => Q z.1.1.1.1.1.1 z.1.1.1.1.1.2 z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 z.2 i)
    (((((((Active.one h1).extra h2).extra h3).extra h4).extra h5).extra h6).extra h7) e s


#print axioms numeric4
end GapStudy.ThreeSort.Local.Obj.Lab
