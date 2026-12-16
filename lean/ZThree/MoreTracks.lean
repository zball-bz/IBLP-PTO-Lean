import ZThree.Track

/-! Tuples of any externally fixed arity can be carried by an
ordinary ordered pair. The decoding theorem works only on legitimate
inputs, which is all that the witness criterion needs. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a μ : Obj D} {X : Type} {τ : Input D X}

theorem Track.up (s : Setting W a μ) (h : Track W a τ) : Track W a (extra τ) := by
  obtain ⟨c,k,d⟩ := h
  refine ⟨fun w => pair (c w.1) w.2,?_,?_⟩
  · rintro t p ⟨x,z⟩ u
    exact p _ _ (k _ p _ u.fst) u.snd
  intro P q
  let F := fun x w => ∃ z, mem z a ∧ ∃ v, mem v a ∧ w=pair z v ∧ P (x,z) v
  have g : Plain W (extra τ) (fun w => F w.1 w.2) := by
    refine Plain.existsPart false (Mark.const s.dom) ?_
    intro Y υ π m z u
    refine Plain.existsPart false (Mark.const s.dom) ?_
    intro Z κ ρ n v t
    let e := m.trans n
    exact (Plain.pair (e.pull (Mark.snd W τ)) (n.pull u) t).and
      (q.comp ((((Subst.fst _ _).trans e).bind (n.pull u)).bind t))
  obtain ⟨R,r,p⟩ := d F g
  let L := fun x y => ∃ i, mem i a ∧ ∃ z, mem z a ∧ x=pair i z ∧
    ∃ u, mem u a ∧ u=pair z y ∧ R i u
  have l : LocalRelation W L := by
    intro X κ x y u v
    refine Plain.existsPart false (Mark.const s.dom) ?_
    intro Y υ π m i t
    refine Plain.existsPart false (Mark.const s.dom) ?_
    intro Z ξ ρ n z w
    let e := m.trans n
    refine (Plain.pair (e.pull u) (n.pull t) w).and (Plain.existsPart false (Mark.const s.dom) ?_)
    intro V ζ σ j b g
    exact (Plain.pair g (j.pull w) ((e.trans j).pull v)).and (r ((n.trans j).pull t) g)
  refine ⟨L,l,?_⟩
  rintro ⟨x,z⟩ m y q
  constructor
  · rintro ⟨i,_,z',_,e,u,g,rfl,t⟩
    change pair (c x) z = _ at e
    obtain ⟨rfl,rfl⟩ := pair_injective e
    obtain ⟨z',_,y',_,k,h⟩ := (p _ m.fst _ g).mp t
    obtain ⟨rfl,rfl⟩ := pair_injective k
    exact h
  intro e
  have t := s.pair _ _ m.snd q
  exact ⟨_,k a s.pair x m.fst,z,m.snd,rfl,_,t,rfl,
    (p _ m.fst _ t).mpr ⟨_,m.snd,_,q,rfl,e⟩⟩

theorem Track.two (s : Setting W a μ) : Track W a (TwoArgs D) := by
  obtain ⟨c,h,k⟩ := (Track.one W a).up s
  have t {b x y : Obj D} (p : WithinSet b (TwoArgs D) (x,y)) :
      WithinSet b (extra (OneArg D)) (x,y) :=
    (WithinSet.one (p _ (.inl rfl))).bind (p _ (.inr rfl))
  refine ⟨c,fun _ d _ p => h _ d _ (t p),?_⟩
  intro P g
  obtain ⟨R,u,v⟩ := k P (g.comp (Subst.up
    (Subst.two (Mark.id W).fst (Mark.snd W (OneArg D)))))
  exact ⟨R,u,fun _ p => v _ (t p)⟩

#print axioms Track.up
#print axioms Track.two
end GapStudy.ThreeSort.Local.Obj
