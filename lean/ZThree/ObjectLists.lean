import ZThree.PhysicalProjection

/-! Images of partial term evaluations and induction for existence
of ground tables. In the image theorem the definition is allowed
to be silent on any collection of numerical inputs. -/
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

variable [_root_.Countable M.R] [_root_.Countable M.F]
    {x₀ : X} {L : X → M.N → Prop} {f : X → M.N → Obj D}

theorem term_image (a : Active W τ x₀)
    (k : Ground H (extra τ) (fun z => L z.1 (digit z.2)))
    (q : Datum H (extra τ) (fun z => f z.1 (digit z.2))) :
    ∃ g, W.has g ∧ ∀ z, mem z g ↔ ∃ i, L x₀ i ∧ z=f x₀ i := by
  let R := fun (i y : Obj D) => L x₀ (digit i) ∧ f x₀ (digit i)=y
  have d : Grade W false 1 (TwoArgs D) (fun z => R z.1 z.2) := by
    let f := (Subst.constant a (TwoArgs D)).bind (Mark.left W)
    exact H.rules.both ((k.price false).comp f)
      ((q.graph false).comp (f.bind (Mark.right W)))
  obtain ⟨b,m,c⟩ := H.schemas.sigma 0 (by omega) (R:=R) d H.numbers.omega
  have p : Grade W false 1 (OneArg D) (fun w => ∃ i, Here i ∧ R i w) := by
    refine H.rules.existsPart false (Mark.const H.numbers.omega) ?_
    intro Y υ π l y j
    exact d.comp (Subst.two j (l.pull (Mark.id _)))
  obtain ⟨g,t,e⟩ := H.rules.sep p m
  refine ⟨g,t,fun z => (e _).trans ?_⟩
  constructor
  · rintro ⟨_,i,_,l,h⟩
    exact ⟨_,l,h.symm⟩
  rintro ⟨i,l,rfl⟩
  have s : R (natObj D i) (f x₀ i) := by unfold R;rw [digit_num];exact ⟨l,rfl⟩
  have w := q.owned (x₀,natObj D i) (a.extra (Scope.down H.numbers.omega (nat_mem _ _)))
  dsimp only at w
  rw [digit_num] at w
  obtain ⟨y,n,_,h⟩ := c _ (nat_mem D i) ⟨_,w,s⟩
  rw [digit_num] at h
  exact ⟨h.symm ▸ n,_,nat_mem D i,s⟩

theorem term_table (a : Active W τ x₀)
    (k : Ground H (extra τ) (fun z => L z.1 (digit z.2)))
    (q : Datum H (extra τ) (fun z => f z.1 (digit z.2))) :
    ∃ g, W.has g ∧ Writes (natObj D) (L x₀) (f x₀) g :=
  term_image (f:=fun x i => pair (natObj D i) (f x i)) a k
    ((Datum.snd H τ).digit.pair q)

theorem number_object {Q : X → M.N → Obj D → Prop}
    (a : Active W τ x₀)
    (q : Ground H (extra (extra τ)) (fun z => Q z.1.1 (digit z.1.2) z.2))
    (base : ∃ y, W.has y ∧ Q x₀ D.B.zero y)
    (next : ∀ i y, W.has y → Q x₀ i y → ∃ z, W.has z ∧ Q x₀ (D.B.succ i) z) :
    ∀ i, ∃ z, W.has z ∧ Q x₀ i z := by
  let P := fun x : Obj D => ∃ y, W.has y ∧ Q x₀ (digit x) y
  have d : Grade W false 1 (OneArg D) P := by
    refine oneEx ?_
    intro Y υ π m y j
    exact (q.price false).comp (((Subst.constant a _).bind (m.pull (Mark.id _))).bind j)
  have h : ∀ i, P (natObj D i) := by
    refine prev_induction H.numbers (H.rules.sep d H.numbers.omega) ?_ ?_
    · unfold P;rw [digit_num];exact base
    intro i m
    unfold P at m ⊢
    rw [digit_num] at m ⊢
    obtain ⟨y,e,r⟩ := m
    exact next i y e r
  intro i
  have k := h i
  unfold P at k
  rwa [digit_num] at k

#print axioms term_table
#print axioms number_object
end GapStudy.ThreeSort.Local.Obj.Lab
