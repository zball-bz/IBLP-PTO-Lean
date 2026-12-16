import ZThree.Parameters

/-!
Fixed-stage pullbacks of supported class predicates. The resulting
families need not be sets of the interpreted class. They suffice for
the relativized induction and minimum principles below.
-/
namespace GapStudy.ThreeSort.Local.Obj
open OmegaY.PTO.Gap.SetTree (Term)
open Function Space
variable {M : Model} {D : Basis M} {A : Space D}
    {X Y : Type} {Γ : Ctx M X} {S : X → Space D}
    {P : Obj D → Prop} {R : Obj D → Obj D → Prop} {b : Bool} {r : ℕ}

theorem Unary.table (d : Unary b r P) (t : LevelCA M r) (S : Space D) :
    ∃ F, ∀ a : S.Label, M.upper a.val F ↔ P (place S a) := by
  obtain ⟨A,k⟩ := d
  obtain ⟨U,u,v⟩ := Space.common A S
  have q : Def b r (realCtx M) (fun x => ∃ h : S.model.has x, P (place S ⟨x,h⟩)) := by
    refine dguard ((S.small.has (realId M)).toDef _ _) ?_
    intro X Γ ι m h
    have w : Address Γ (fun _ => S) (fun z => place S ⟨ι z,h z⟩) :=
      ⟨fun z => ⟨_,h z⟩,real (m.real (realId _)),fun _ => rfl⟩
    exact k (.const U) (.fixed u) (seen_one (w.up (.fixed v)))
  obtain ⟨F,e⟩ := q.realizeR t
  exact ⟨F,fun a => (e a.val).trans ⟨fun ⟨_,p⟩ => p,fun p => ⟨a.property,p⟩⟩⟩

theorem Binary.table (d : Binary b r R) (t : LevelCA M r) (S T : Space D) :
    ∃ F, ∀ (a : S.Label) (b : T.Label), D.B.edge F a.val b.val ↔ R (place S a) (place T b) := by
  obtain ⟨A,k⟩ := d
  obtain ⟨U,u,v⟩ := Space.common A S
  obtain ⟨V,a,w⟩ := Space.common U T
  let Q := fun x y => ∃ i : S.model.has x, ∃ j : T.model.has y, R (place S ⟨x,i⟩) (place T ⟨y,j⟩)
  have q : BinaryAt (M:=M) b r Q := by
    intro X Γ x y h l
    refine dguard ((S.small.has h).toDef _ _) ?_
    intro Y Δ π m i
    refine dguard ((T.small.has (m.real l)).toDef _ _) ?_
    intro Z Θ ρ n j
    have f : Address Θ (fun _ => S) (fun z => place S ⟨x (π (ρ z)),i (ρ z)⟩) :=
      ⟨fun z => ⟨_,i (ρ z)⟩,real ((m.trans n).real h),fun _ => rfl⟩
    have g : Address Θ (fun _ => T) (fun z => place T ⟨y (π (ρ z)),j z⟩) :=
      ⟨fun z => ⟨_,j z⟩,real ((m.trans n).real l),fun _ => rfl⟩
    exact k (.const V) (.fixed (Space.le_trans u a))
      (seen_two (f.up (.fixed (Space.le_trans v a))) (g.up (.fixed w)))
  obtain ⟨F,e⟩ := ranked_family D.B t q
  exact ⟨F,fun i j => (e _ _).trans ⟨fun ⟨_,_,p⟩ => p,fun p => ⟨i.property,j.property,p⟩⟩⟩

theorem Unary.first (d : Unary b r P) (t : LevelCA M r) (e : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, before y x → ¬P y := by
  obtain ⟨x,h⟩ := e
  obtain ⟨S,a,rfl⟩ := rep x
  obtain ⟨F,q⟩ := d.table t S
  obtain ⟨y,p,m,l⟩ := S.good.wf F ⟨a.val,a.property,(q a).mpr h⟩
  let z : S.Label := ⟨y,p⟩
  refine ⟨_,(q z).mp m,?_⟩
  intro u b n
  obtain ⟨v,rfl⟩ := Inside.before (S:=S) (y:=place S z) ⟨z,rfl⟩ b
  exact l _ v.property ((before_at _ _).mp b) ((q _).mpr n)

theorem Unary.induction (d : Unary b r P) (t : LevelCA M r)
    (step : ∀ x, (∀ y, before y x → P y) → P x) : ∀ x, P x := by
  by_contra! p
  have v : Unary (!b) r (fun x => ¬P x) := Cost.neg d
  obtain ⟨x,h,q⟩ := v.first t p
  exact h (step x fun y e => not_not.mp (q _ e))

theorem Unary.mem_induction (d : Unary b r P) (t : LevelCA M r)
    (step : ∀ x, (∀ y, mem y x → P y) → P x) : ∀ x, P x :=
  d.induction t fun x h => step x fun y m => h y (earlier m)

#print axioms Unary.first
#print axioms Unary.mem_induction
#print axioms Binary.table
end GapStudy.ThreeSort.Local.Obj
