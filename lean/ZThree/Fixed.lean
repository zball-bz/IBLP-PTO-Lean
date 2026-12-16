import ZThree.Mostowski

/-! The membership collapse fixes each transitive part of its
source, including every subset of naturals once its members are
among the generators. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b c x y z : Obj D} {R : Obj D → Obj D → Prop}
    {f : Obj D → Obj D} {r : ℕ}

def Sub (a b : Obj D) := ∀ z, mem z a → mem z b

omit [Adequate D] in
theorem Sub.refl (a : Obj D) : Sub a a := fun _ h => h
omit [Adequate D] in
theorem Sub.trans (h : Sub a b) (k : Sub b c) : Sub a c := fun _ m => k _ (h _ m)

theorem SetMap.sub (p : SetMap W a f) (v : W.has b) (h : Sub b a) : SetMap W b f := by
  obtain ⟨g,t,e⟩ := p
  let P := fun z => ∃ i, mem i b ∧ ∃ j, before j g ∧ z=pair i j
  have d : Predicate W P := by
    intro X τ z q
    refine exMember (Mark.const v) ?_
    intro Y υ π m i r
    refine exEarlier (Mark.const t) ?_
    intro Z κ ρ n j l
    exact ((m.trans n).mark q).pair (n.mark r) l
  obtain ⟨u,c,k⟩ := d.sep t
  refine ⟨u,c,fun x y => (k _).trans ⟨?_,?_⟩⟩
  · rintro ⟨w,i,m,j,_,l⟩
    obtain ⟨rfl,rfl⟩ := pair_injective l
    exact ⟨m,((e _ _).mp w).2⟩
  rintro ⟨m,l⟩
  have q := (e _ _).mpr ⟨h _ m,l⟩
  exact ⟨q,x,m,y,q.bounds.2,rfl⟩

omit [Adequate D] in
theorem Collapses.fix_one (p : Collapses a mem f) (m : mem x a)
    (s : Sub x a) (h : ∀ y, mem y x → f y=y) : f x=x := by
  refine extensional fun z => (p _ m _).trans ⟨?_,?_⟩
  · rintro ⟨y,_,u,rfl⟩
    rw [h _ u];exact u
  exact fun u => ⟨z,s _ u,u,h _ u⟩

theorem Collapses.fixes (p : Collapses a mem f) (k : SetMap W a f)
    (t : W.has b) (u : Trans b) (s : Sub b a) : ∀ x, mem x b → f x=x := by
  let P := fun x => mem x a ∧ f x=x
  have d : Predicate W P := fun h => k.link.link h h
  have q : ∀ x, mem x b → P x := by
    refine (well_mem t).simple t d ?_
    intro x h ih
    exact ⟨s _ h,p.fix_one (s _ h) (fun _ m => s _ (u _ h _ m))
      fun _ m => (ih _ (u _ h _ m) m).2⟩
  exact fun _ m => (q _ m).2

theorem Collapses.subset_fixed (p : Collapses a mem f) (k : SetMap W a f)
    (t : W.has b) (u : Trans b) (s : Sub b a) (q : Sub x b) (v : mem x a) : f x=x :=
  p.fix_one v (q.trans s) fun _ m => p.fixes k t u s _ (q _ m)

#print axioms Collapses.fixes
#print axioms Collapses.subset_fixed
end GapStudy.ThreeSort.Local.Obj
