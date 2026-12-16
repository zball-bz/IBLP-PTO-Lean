import ZThree.CardinalStages

/-! Induction relative to represented subsets of an object.
A relation may be bounded-definable with parameters, or can be
presented by an ordinary graph in the working scope.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {R : Obj D → Obj D → Prop} {P : Obj D → Prop}
    {X : Type} {τ : Input D X} {f g h : X → Obj D} {a x y : Obj D}

def LocalRelation (W : Scope D) (R : Obj D → Obj D → Prop) :=
  ∀ ⦃X : Type⦄ ⦃τ : Input D X⦄ ⦃f g⦄, Mark W τ f → Mark W τ g →
    Plain W τ (fun w => R (f w) (g w))

theorem LocalRelation.link (d : LocalRelation W R) : Link W R := fun h k => (d h k).fast

theorem Plain.entry (a : Mark W τ f) (b : Mark W τ g) (c : Mark W τ h) :
    Plain W τ (fun w => Obj.mem (Obj.pair (g w) (h w)) (f w)) :=
  fun {_} e {_ _ _} m => (m.pull (a.widen e)).entry (m.pull (b.widen e)) (m.pull (c.widen e))

theorem Plain.ordinal (a : Mark W τ f) : Plain W τ (fun w => Ordinal (f w)) :=
  fun {_} e {_ _ _} m => (m.pull (a.widen e)).ordinal

theorem Plain.iff {P' Q' : X → Prop} (p : Plain W τ P') (q : Plain W τ Q') :
    Plain W τ (fun x => P' x ↔ Q' x) :=
  fun {_} e {_ _ _} m => (p e m).iff (q e m)

theorem Plain.existsPart {P : X → Obj D → Prop} (c : Bool) (a : Mark W τ f)
    (d : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → Plain W υ (fun w => P (π w) (y w))) :
    Plain W τ (fun x => ∃ y, Part c y (f x) ∧ P x y) :=
  Plain.some c a (d _ (Subst.fst _ _) _ (Mark.snd _ _))

theorem Plain.forallPart {P : X → Obj D → Prop} (c : Bool) (a : Mark W τ f)
    (d : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → Plain W υ (fun w => P (π w) (y w))) :
    Plain W τ (fun x => ∀ y, Part c y (f x) → P x y) :=
  Plain.each c a (d _ (Subst.fst _ _) _ (Mark.snd _ _))

def Well (W : Scope D) (a : Obj D) (R : Obj D → Obj D → Prop) :=
  ∀ b, W.has b → (∃ x, mem x a ∧ mem x b) →
    ∃ x, mem x a ∧ mem x b ∧ ∀ y, mem y a → R y x → ¬mem y b

theorem well_before (h : W.has a) : Well W a before := by
  rintro b q ⟨x,t,v⟩
  obtain ⟨c,_,u⟩ := ((Mark.id W).mem (Mark.const q)).sep h
  obtain ⟨y,m,l⟩ := least c ⟨x,(u _).mpr ⟨t,v⟩⟩
  exact ⟨y,((u _).mp m).1,((u _).mp m).2,fun _ h k r => l _ k ((u _).mpr ⟨h,r⟩)⟩

omit [Adequate D] in
theorem Well.smaller {T : Obj D → Obj D → Prop} (w : Well W a R)
    (p : ∀ x y, mem x a → mem y a → T x y → R x y) : Well W a T := by
  intro b c e
  obtain ⟨x,h,k,t⟩ := w b c e
  exact ⟨x,h,k,fun y g f => t _ g (p y x g h f)⟩

theorem well_mem (h : W.has a) : Well W a mem :=
  (well_before h).smaller fun _ _ _ _ => earlier

theorem Well.irrefl (h : Well W a R) (u : W.has a) (p : mem x a) : ¬R x x := by
  have v := Scope.down u p
  obtain ⟨z,m,k,t⟩ := h (dbl x x) (Scope.dbl v v) ⟨_,p,(mem_dbl _ _ _).mpr (.inl rfl)⟩
  obtain rfl := or_self_iff.mp ((mem_dbl _ _ _).mp k)
  exact fun e => t _ m e k

theorem Well.induct (h : Well W a R) (u : W.has a) (p : Slice W a P)
    (step : ∀ x, mem x a → (∀ y, mem y a → R y x → P y) → P x) :
    ∀ x, mem x a → P x := by
  obtain ⟨b,v,e⟩ := p.neg u
  intro x m
  by_contra q
  obtain ⟨z,j,k,t⟩ := h b v ⟨_,m,(e _).mpr ⟨m,q⟩⟩
  exact ((e _).mp k).2 (step _ j fun _ l w => not_not.mp fun r => t _ l w
    ((e _).mpr ⟨l,r⟩))

theorem Well.simple (h : Well W a R) (u : W.has a) (d : Predicate W P)
    (step : ∀ x, mem x a → (∀ y, mem y a → R y x → P y) → P x) :
    ∀ x, mem x a → P x := h.induct u (d.sep u) step

#print axioms Well.induct
#print axioms well_mem
end GapStudy.ThreeSort.Local.Obj
