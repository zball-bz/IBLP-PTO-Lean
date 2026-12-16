import ZThree.ReflectiveHeight

/-! Concatenating two finite groups of parameters. In particular
we allow a group coded by an ordered pair to be decoded without
changing the cost of a definition with additional parameters.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} {W : Scope D}
    {X Y Z : Type} {τ : Input D X} {υ : Input D Y} {κ : Input D Z}
    {π : Z → X} {ρ : Z → Y} {x : X} {y : Y}

def joint (τ : Input D X) (υ : Input D Y) : Input D (X × Y) :=
  {f | (∃ t ∈ τ, f = t ∘ Prod.fst) ∨ ∃ u ∈ υ, f=u ∘ Prod.snd}

theorem Subst.joint (m : Subst W κ τ π) (n : Subst W κ υ ρ) :
    Subst W κ (Obj.joint τ υ) (fun z => (π z,ρ z)) := by
  rintro _ (⟨t,h,rfl⟩|⟨u,h,rfl⟩)
  · exact m t h
  exact n u h

theorem Subst.first (W : Scope D) (τ : Input D X) (υ : Input D Y) :
    Subst W (Obj.joint τ υ) τ Prod.fst := fun _ h => .inl (.inl ⟨_,h,rfl⟩)
theorem Subst.second (W : Scope D) (τ : Input D X) (υ : Input D Y) :
    Subst W (Obj.joint τ υ) υ Prod.snd := fun _ h => .inl (.inr ⟨_,h,rfl⟩)

theorem Active.left {z : Obj D} (p : Active W (Obj.extra τ) (x,z)) : Active W τ x :=
  (Subst.fst W τ).active p
theorem Active.right {z : Obj D} (p : Active W (Obj.extra τ) (x,z)) : W.has z :=
  (Mark.snd W τ).active p

theorem WithinSet.active {t : Obj D} (p : WithinSet t τ x) (h : W.has t) : Active W τ x :=
  fun _ m => Scope.down h (p _ m)

variable [Adequate D]

def Decode (τ : Input D X) (code : X → Obj D) :=
  ∀ ⦃W : Scope D⦄ ⦃r : ℕ⦄, Rules W r →
    ∀ ⦃Y : Type⦄ ⦃υ : Input D Y⦄ ⦃f : Y → Obj D⦄ ⦃b : Bool⦄ ⦃P : X × Y → Prop⦄,
      Mark W υ f → Grade W b r (joint τ υ) P →
        Grade W b r υ (fun y => ∃ x, Active W τ x ∧ code x=f y ∧ P (x,y))

def Packs (τ : Input D X) :=
  ∃ c : X → Obj D, Injective c ∧
    (∀ t, Paired t → ∀ x, WithinSet t τ x → mem (c x) t) ∧ Decode τ c

theorem Packs.one (D : Basis M) [Adequate D] : Packs (OneArg D) := by
  refine ⟨id,injective_id,fun _ _ _ h => h id rfl,?_⟩
  intro W r s Y υ f b P m p
  refine (p.comp ((Subst.one m).joint (.refl _ _))).congr ?_
  intro y a
  exact ⟨fun q => ⟨_,.one (m.active a),rfl,q⟩,fun ⟨x,_,e,q⟩ =>
    by obtain rfl : x=f y := e;exact q⟩

theorem Decode.up {c : X → Obj D} (d : Decode τ c) :
    Decode (extra τ) (fun x => pair (c x.1) x.2) := by
  intro W r s Y υ f b P m p
  let R := fun y => ∃ u, before u (f y) ∧ ∃ z, before z (f y) ∧
    f y=pair u z ∧ ∃ x, Active W τ x ∧ c x=u ∧ P ((x,z),y)
  have q : Grade W b r υ R := by
    refine s.existsPart true m ?_
    intro Z κ π n u h
    refine s.existsPart true (n.pull m) ?_
    intro T ξ ρ l z k
    let t := n.trans l
    refine s.both ((Plain.pair (t.pull m) (l.pull h) k).grade _ _) ?_
    let g := Subst.second W τ ξ
    have a := (Subst.first W τ ξ).bind (g.pull k)
    exact d s (l.pull h) (p.comp (a.joint (t.trans g)))
  refine q.congr ?_
  intro y a
  constructor
  · rintro ⟨u,_,z,l,e,x,t,rfl,w⟩
    exact ⟨(x,z),t.extra (Scope.lower (m.active a) l),e.symm,w⟩
  rintro ⟨⟨x,z⟩,j,e,w⟩
  change pair (c x) z=f y at e
  exact ⟨_,e ▸ (before_pair (c x) z).1,_,e ▸ (before_pair (c x) z).2,e.symm,
    _,j.left,rfl,w⟩

theorem Packs.up (p : Packs τ) : Packs (extra τ) := by
  obtain ⟨c,h,u,k⟩ := p
  refine ⟨_,?_,?_,k.up⟩
  · rintro ⟨x,z⟩ ⟨y,t⟩ e
    obtain ⟨a,b⟩ := pair_injective e
    exact Prod.ext (h a) b
  rintro t p ⟨x,z⟩ e
  exact p _ _ (u _ p _ e.fst) e.snd

#print axioms Packs.up
end GapStudy.ThreeSort.Local.Obj
