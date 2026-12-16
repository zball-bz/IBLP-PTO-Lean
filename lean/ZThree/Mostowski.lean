import ZThree.OrderType

/-! The collapse of an extensional relation is injective, with
transitive range. All inductions use represented predicates. No
external well-foundedness of the source is assumed. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b c x y z : Obj D} {R : Obj D → Obj D → Prop}
    {f : Obj D → Obj D} {r : ℕ}

def ExtensionalOn (a : Obj D) (R : Obj D → Obj D → Prop) :=
  ∀ x y, mem x a → mem y a → (∀ z, mem z a → (R z x ↔ R z y)) → x=y

theorem SetMap.link (h : SetMap W a f) : LocalRelation W (fun x y => mem x a ∧ f x=y) := by
  obtain ⟨g,t,k⟩ := h
  intro X τ x y s u
  exact (Plain.entry (Mark.const t) s u).congr fun _ => k _ _

theorem SetMap.equal (h : SetMap W a f) :
    Link W (fun x y => mem x a ∧ mem y a ∧ f x=f y) := by
  obtain ⟨g,t,k⟩ := h
  intro X τ x y s u
  let P := fun w => ∃ z, before z g ∧ At g (x w) z ∧ At g (y w) z
  have q : Fast W τ P := by
    refine exEarlier (Mark.const t) ?_
    intro Y υ π m z v
    exact ((Mark.const t).entry (m.mark s) v).and ((Mark.const t).entry (m.mark u) v)
  refine q.congr fun w => ⟨?_,?_⟩
  · rintro ⟨z,_,l,r⟩
    obtain ⟨a,l⟩ := (k _ _).mp l
    obtain ⟨b,r⟩ := (k _ _).mp r
    exact ⟨a,b,l.trans r.symm⟩
  rintro ⟨a,b,e⟩
  have v := (k _ _).mpr ⟨a,e⟩
  exact ⟨_,v.bounds.2,v,(k _ _).mpr ⟨b,rfl⟩⟩

theorem Collapses.injective (p : Collapses a R f) (h : SetMap W a f) (v : W.has a)
    (s : Well W a R) (e : ExtensionalOn a R)
    (m : mem x a) (n : mem y a) (q : f x=f y) : x=y := by
  let P := fun x => ∀ y, mem y a → (mem x a ∧ mem y a ∧ f x=f y) → x=y
  have d : Predicate W P := by
    intro X τ x t
    refine allMember (Mark.const v) ?_
    intro Y υ π i y k
    exact (h.equal (i.mark t) k).imp ((i.mark t).eq k)
  refine s.simple v d ?_ x m y n ⟨m,n,q⟩
  rintro x l ih y b ⟨_,_,r⟩
  refine e x y l b fun z t => ?_
  constructor
  · intro g
    have w := p.image t l g
    rw [r] at w
    obtain ⟨i,a,k,u⟩ := (p _ b _).mp w
    exact (ih z t g i a ⟨t,a,u.symm⟩).symm ▸ k
  intro g
  have w := p.image t b g
  rw [←r] at w
  obtain ⟨i,a,k,u⟩ := (p _ l _).mp w
  exact ih i a k z t ⟨a,t,u⟩ ▸ k

theorem Collapses.reflects (p : Collapses a R f) (h : SetMap W a f) (v : W.has a)
    (s : Well W a R) (e : ExtensionalOn a R) (m : mem x a) (n : mem y a) :
    mem (f x) (f y) ↔ R x y := by
  refine ⟨?_,p.image m n⟩
  intro r
  obtain ⟨z,t,k,u⟩ := (p _ n _).mp r
  exact p.injective h v s e t m u ▸ k

omit [Adequate D] in
theorem Collapses.trans_range (p : Collapses a R f) (k : RangeOf f a b) : Trans b := by
  intro x u y w
  obtain ⟨x,m,rfl⟩ := (k _).mp u
  obtain ⟨y,n,_,rfl⟩ := (p _ m _).mp w
  exact (k _).mpr ⟨_,n,rfl⟩

theorem mostowski (s : Schemas W (r+1)) (v : W.has a) (d : LocalRelation W R)
    (w : Well W a R) (e : ExtensionalOn a R) :
    ∃ b f, W.has b ∧ SetMap W a f ∧ Collapses a R f ∧ RangeOf f a b ∧ Trans b ∧
      (∀ x y, mem x a → mem y a → f x=f y → x=y) ∧
      ∀ x y, mem x a → mem y a → (mem (f x) (f y) ↔ R x y) := by
  obtain ⟨f,h,p⟩ := collapse s v d w
  obtain ⟨b,u,k⟩ := h.range v
  exact ⟨b,f,u,h,p,k,p.trans_range k,fun _ _ => p.injective h v w e,
    fun _ _ => p.reflects h v w e⟩

#print axioms mostowski
end GapStudy.ThreeSort.Local.Obj
