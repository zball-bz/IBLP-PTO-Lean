import ZThree.Prepared

/-! Bounded graph operations in the current ambient scope. The
ability to select a preimage is proved by the canonical order on
a *given* set and a definable relation. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b c f g u v i x y z : Obj D} {R : Obj D → Obj D → Prop}

theorem graph_of_link (d : Link W R) (s : W.has a) (t : W.has b)
    (h : ∀ x, mem x a → ∃ y, mem y b ∧ R x y)
    (k : ∀ x, mem x a → ∀ y, mem y b → ∀ z, mem z b → R x y → R x z → y=z) :
    ∃ g, W.has g ∧ MapOn a b g ∧ ∀ x y, At g x y ↔ mem x a ∧ mem y b ∧ R x y := by
  obtain ⟨g,m,e⟩ := d.slice s t
  have p : Table a b R g := by
    intro x y
    refine (e _).trans ⟨?_,fun ⟨u,v,l⟩ => ⟨_,u,_,v,rfl,l⟩⟩
    rintro ⟨x',u,y',v,q,l⟩
    obtain ⟨rfl,rfl⟩ := pair_injective q
    exact ⟨u,v,l⟩
  refine ⟨g,m,⟨?_,?_,?_⟩,p⟩
  · intro z r
    obtain ⟨x,l,y,t,w,_⟩ := (e _).mp r
    exact ⟨x,l,y,t,w⟩
  · exact fun _ l _ u _ v q r => k _ l _ u _ v ((p _ _).mp q).2.2 ((p _ _).mp r).2.2
  intro x l
  obtain ⟨y,u,v⟩ := h x l
  exact ⟨_,u,(p _ _).mpr ⟨l,u,v⟩⟩

theorem least_values (d : Link W R) (s : W.has a) (t : W.has b)
    (h : ∀ x, mem x a → ∃ y, mem y b ∧ R x y) :
    ∃ g, W.has g ∧ MapOn a b g ∧ ∀ x y, At g x y → R x y := by
  let P := fun x y => mem y b ∧ R x y
  have e : Link W P := fun x y => (y.mem (Mark.const t)).and (d x y)
  have l : ∀ x, mem x a → ∃ y, mem y b ∧ Select P x y := by
    intro x m
    obtain ⟨y,p⟩ := Link.first e (x:=x) (h _ m)
    exact ⟨_,p.1.1,p⟩
  obtain ⟨g,u,v,k⟩ := graph_of_link (Link.select e) s t l
    (fun _ _ _ _ _ _ p q => First.unique p q)
  exact ⟨g,u,v,fun _ _ c => ((k _ _).mp c).2.2.1.2⟩

theorem MapOn.unique (h : MapOn a b g) (p : At g x y) (q : At g x z) : y=z :=
  h.2.1 _ (h.1.read p).1 _ (h.1.read p).2 _ (h.1.read q).2 p q

theorem MapOn.value (h : MapOn a b g) (p : mem x a) : ∃ y, mem y b ∧ At g x y := h.2.2 x p

theorem MapOn.extend_target (h : MapOn a b g) (p : Sub b c) : MapOn a c g := by
  refine ⟨?_,fun _ _ _ _ _ _ => h.unique,?_⟩
  · intro z m
    obtain ⟨x,l,y,k,e⟩ := h.1 _ m
    exact ⟨x,l,y,p _ k,e⟩
  intro i m
  obtain ⟨x,l,u⟩ := h.value m
  exact ⟨x,p _ l,u⟩

theorem MapOn.lift (h : MapOn a b g) (d : Onto c b f) (l : W.has g)
    (r : W.has f) (u : W.has a) (v : W.has b) (w : W.has c) :
    ∃ t, W.has t ∧ MapOn a c t ∧
      ∀ i x y, At t i x → At g i y → At f x y := by
  let R := fun i x => ∃ y, mem y b ∧ At g i y ∧ At f x y
  have q : Link W R := by
    intro X τ i x t z
    refine exMember (Mark.const v) ?_
    intro Y υ π m y k
    exact ((Mark.const l).entry (m.mark t) k).and ((Mark.const r).entry (m.mark z) k)
  have z : ∀ i, mem i a → ∃ x, mem x c ∧ R i x := by
    intro i m
    obtain ⟨y,b,h⟩ := h.value m
    obtain ⟨x,p,t⟩ := d.1 _ b
    exact ⟨_,p,y,b,h,t⟩
  obtain ⟨t,u,v,e⟩ := least_values q u w z
  refine ⟨t,u,v,?_⟩
  intro i x y p m
  obtain ⟨z,_,a,b⟩ := e _ _ p
  exact h.unique a m ▸ b

#print axioms graph_of_link
#print axioms MapOn.lift
end GapStudy.ThreeSort.Local.Obj
