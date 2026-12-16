import ZThree.Strata

/-! Extensionality, retention of birth ordinals, presence of older
objects when they exist, and a general least-witness requirement. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b μ : Obj D} {X : Type} {τ : Input D X} {f g : X → Obj D}

theorem Plain.le (p : Mark W τ f) (q : Mark W τ g) :
    Plain W τ (fun x => NotAfter (f x) (g x)) :=
  (Plain.before p q).or (Plain.eq p q)

theorem birth_low : LocalRelation W (@AtBirth M D) := by
  intro X τ i x p q
  refine (Plain.ordinal p).and ((Plain.le p q).and
    (((Plain.ordinal q).imp (Plain.le q p)).and (Plain.forallPart true q ?_)))
  intro Y υ π m j l
  exact (Plain.ordinal l).imp (Plain.le l (m.pull p))

def Retains (t : Obj D) := ∀ x, mem x t → ∀ i, AtBirth i x → mem i t
def HasEarlier (a t : Obj D) :=
  ∀ i, mem i t → (∃ x, mem x a ∧ before x i) → ∃ x, mem x t ∧ before x i

def Minimum (a : Obj D) (τ : Input D X) (P : X → Obj D → Prop) (t : Obj D) :=
  ∀ x, WithinSet t τ x → ∀ y, mem y a → First (P x) y → mem y t

theorem Track.minimum (s : Setting W a μ) (h : Track W a τ)
    {P : X → Obj D → Prop} (d : Plain W (extra τ) (fun w => P w.1 w.2)) :
    Demand W a μ (Minimum a τ P) := by
  have q : Plain W (extra τ) (fun w => First (P w.1) w.2) := by
    refine d.and (Plain.forallPart true (Mark.snd W τ) ?_)
    intro Y υ π m y t
    exact (d.comp (((Subst.fst W τ).trans m).bind t)).neg
  refine (h.reflect (P:=fun x => First (P x)) s q).weaken ?_
  intro t _ _ l x k y v e
  obtain ⟨z,u,g⟩ := l x k ⟨y,v,e⟩
  exact g.unique e ▸ u

theorem extensional_demand (s : Setting W a μ) (t : Trans a) :
    Demand W a μ (fun b => ExtensionalOn b mem) := by
  let P := fun x : Obj D × Obj D => fun z => ¬(mem z x.1 ↔ mem z x.2)
  have k : Plain W (extra (TwoArgs D)) (fun w => P w.1 w.2) := by
    let j := Mark.snd W (TwoArgs D)
    exact ((Plain.mem j (Mark.left W).fst).iff (Plain.mem j (Mark.right W).fst)).neg
  refine ((Track.two s).reflect (P:=P) s k).weaken ?_
  intro b _ u e x y m n p
  have v : WithinSet b (TwoArgs D) (x,y) := by
    rintro _ (rfl|rfl)
    · exact m
    exact n
  refine extensional fun z => ?_
  by_contra w
  have l : mem z a := by
    by_cases q : mem z x
    · exact t _ (u _ m) _ q
    exact t _ (u _ n) _ (not_not.mp fun k => w (iff_of_false q k))
  obtain ⟨i,c,d⟩ := e _ v ⟨_,l,w⟩
  exact d (p _ c)

theorem earlier_demand (s : Setting W a μ) : Demand W a μ (HasEarlier a) :=
  Demand.witness s (R:=fun i x => before x i) (fun _ _ _ _ i x => Plain.before x i)

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local.Obj
open Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {S : Space D} {μ : Obj D}

theorem retain_demand (s : Setting W (level S) μ) : Demand W (level S) μ Retains := by
  have p : LocalRelation W (fun x i => AtBirth i x) :=
    fun _ _ _ _ x i => birth_low i x
  refine (Demand.witness s p).weaken ?_
  intro t _ u h x m i n
  have w := n.2.1.down ((mem_level _ _).mp (u _ m))
  obtain ⟨j,b,k⟩ := h _ m ⟨i,(mem_level _ _).mpr w,n⟩
  exact k.unique n ▸ b

#print axioms retain_demand
#print axioms extensional_demand
end GapStudy.ThreeSort.Local.Obj
