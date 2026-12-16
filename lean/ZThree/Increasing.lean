import ZThree.FirstCardinal

/-! A represented strictly increasing relation with full domain
witnesses non-strict comparison, even when its range is not an
initial segment. Only induction on a low counterexample predicate
is needed.
-/
namespace GapStudy.ThreeSort.Local.Height
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {A H : Height B}
    {R : M.R → M.R → Prop}

theorem no_down (p : Binary (M:=M) R) (d : ∀ x, A.has x → ∃ y, R x y)
    (w : ∀ x y, R x y → A.has y)
    (inc : ∀ x y z t, A.has x → A.has z → R x y → R z t → A.lt x z → A.lt y t) :
    ∀ x, A.has x → ∀ y, R x y → ¬ A.lt y x := by
  let P := fun x => ∀ y, R x y → ¬ A.lt y x
  have e : Simple (realCtx M) P := by
    refine allR ?_
    intro X Γ π m y t
    have f := m.real (realId _)
    exact (p f t).imp (A.lt_def t f).neg
  refine A.wf.simple B.low e ?_
  intro x a h y k l
  have u := w _ _ k
  obtain ⟨z,q⟩ := d _ u
  exact h _ u l _ q (inc _ _ _ _ u a q k l)

theorem le_of_increasing (t : LevelCA M 1) (p : Binary (M:=M) R)
    (d : ∀ x, A.has x → ∃ y, R x y) (w : ∀ x y, R x y → H.has y)
    (inc : ∀ x y z t, A.has x → A.has z → R x y → R z t → A.lt x z → H.lt y t) :
    Le A H := by
  by_contra b
  obtain ⟨i,h,k⟩ := lt_iff_cut.mp ((below_iff t).mp b)
  obtain ⟨V,m,o⟩ := k.1
  let T := fun x y => ∃ z, R x z ∧ V z y
  have f : Binary (M:=M) T := by
    intro X Γ x y l u
    refine exR ?_
    intro Y Δ π n z q
    exact (p (n.real l) q).and (m.small q (n.real u))
  have a : ∀ x, A.has x → ∃ y, T x y := by
    intro x l
    obtain ⟨z,g⟩ := d _ l
    obtain ⟨y,j⟩ := o _ (w _ _ g)
    exact ⟨_,_,g,j⟩
  obtain ⟨y,z,g,v⟩ := a i h
  refine no_down (A:=A) f a ?_ ?_ i h y ⟨_,g,v⟩
    (((A.cut_domain _ _).mp (m.typed v).2).2)
  · rintro _ _ ⟨_,_,l⟩
    exact ((A.cut_domain _ _).mp (m.typed l).2).1
  rintro x u y v xh yh ⟨p,c,f⟩ ⟨q,j,l⟩ r
  exact (A.cut_order _ _ _).mp ((m.ordered f l).mp (inc _ _ _ _ xh yh c j r))

theorem le_of_map (t : LevelCA M 1) (f : M.R → M.R)
    (p : ∀ {X : Type} {Γ : Ctx M X} {x}, Term Γ.real x → Real Γ (fun w => f (x w)))
    (d : ∀ x, A.has x → H.has (f x))
    (q : ∀ x y, A.has x → A.has y → A.lt x y → H.lt (f x) (f y)) :
    Le A H := by
  refine le_of_increasing (A:=A) (H:=H) (R:=fun x y => A.has x ∧ f x=y)
    t (fun h k => (A.has_def h).and ((p h).eq (real k))) (fun _ l => ⟨_,l,rfl⟩) ?_ ?_
  · rintro x _ ⟨m,rfl⟩
    exact d x m
  rintro x _ y _ a b ⟨_,rfl⟩ ⟨_,rfl⟩
  exact q _ _ a b

#print axioms le_of_increasing
#print axioms le_of_map
end GapStudy.ThreeSort.Local.Height
