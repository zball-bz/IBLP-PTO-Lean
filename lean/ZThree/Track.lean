import ZThree.Demand

/-! A way to transport the arguments of a finite-arity predicate
through a single input object. The number of arguments is left
abstract; extension by one argument is proved separately. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a μ t : Obj D} {R : Obj D → Obj D → Prop}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {x : X} {z : Obj D}

def WithinSet (a : Obj D) (τ : Input D X) (x : X) := ∀ f ∈ τ, mem (f x) a

omit [Adequate D] in
theorem WithinSet.up (p : WithinSet t τ x) (h : Sub t a) : WithinSet a τ x :=
  fun _ m => h _ (p _ m)

omit [Adequate D] in
theorem WithinSet.bind (p : WithinSet t τ x) (m : mem z t) :
    WithinSet t (extra τ) (x,z) := by
  rintro _ (rfl|⟨u,rfl⟩)
  · exact m
  exact p _ u.property

omit [Adequate D] in
theorem WithinSet.fst (p : WithinSet t (extra τ) (x,z)) : WithinSet t τ x :=
  fun _ h => p _ (Route.fst τ h)
omit [Adequate D] in
theorem WithinSet.snd (p : WithinSet t (extra τ) (x,z)) : mem z t :=
  p _ (.inl rfl)

omit [Adequate D] in
theorem WithinSet.one {x : Obj D} (p : mem x t) : WithinSet t (OneArg D) x := by
  rintro _ rfl
  exact p

def Track (W : Scope D) (a : Obj D) (τ : Input D X) :=
  ∃ code : X → Obj D,
    (∀ t, Paired t → ∀ x, WithinSet t τ x → mem (code x) t) ∧
    ∀ P : X → Obj D → Prop, Plain W (extra τ) (fun w => P w.1 w.2) →
      ∃ R, LocalRelation W R ∧ ∀ x, WithinSet a τ x → ∀ y, mem y a → (R (code x) y ↔ P x y)

theorem Track.one (W : Scope D) (a : Obj D) : Track W a (OneArg D) := by
  refine ⟨id,fun _ _ _ h => h id rfl,?_⟩
  intro P k
  exact ⟨P,fun _ _ _ _ x y => k.comp ((Subst.one x).bind y),fun _ _ _ _ => Iff.rfl⟩

def Reflects (a : Obj D) (τ : Input D X) (P : X → Obj D → Prop) (t : Obj D) :=
  ∀ x, WithinSet t τ x → (∃ y, mem y a ∧ P x y) → ∃ y, mem y t ∧ P x y

theorem Demand.witness (s : Setting W a μ) (d : LocalRelation W R) :
    Demand W a μ (fun t => ∀ x, mem x t →
      (∃ y, mem y a ∧ R x y) → ∃ y, mem y t ∧ R x y) := by
  let F := fun x y => mem y a ∧ R x y
  have p : LocalRelation W F :=
    fun _ _ _ _ x y => (Plain.mem y (Mark.const s.dom)).and (d x y)
  have q : LocalTriple W (fun x _ y => Select F x y) := by
    intro X τ x z y h _ k
    refine (p h k).and (Plain.forallPart true k ?_)
    intro Y υ π m w u
    exact (p (m.pull h) u).neg
  have r := Rule.function s.basis.coding s.dom q
    (fun _ _ _ _ _ _ _ _ p q => First.unique p q)
  refine ⟨_,r,?_⟩
  intro t _ _ g x v e
  obtain ⟨y,f⟩ := Link.first (x:=x) p.link e
  exact ⟨y,g x v x v y f.1.1 f,f.1.2⟩

theorem Track.reflect (s : Setting W a μ) (h : Track W a τ)
    {P : X → Obj D → Prop} (d : Plain W (extra τ) (fun w => P w.1 w.2)) :
    Demand W a μ (Reflects a τ P) := by
  obtain ⟨c,k,p⟩ := h
  obtain ⟨R,r,l⟩ := p P d
  refine ((Demand.pair s).and s (Demand.witness s r)).weaken ?_
  rintro t _ m ⟨e,q⟩ x v ⟨y,a,b⟩
  have z := l x (v.up m)
  obtain ⟨u,n,f⟩ := q (c x) (k t e x v) ⟨y,a,(z y a).mpr b⟩
  exact ⟨u,n,(z _ (m _ n)).mp f⟩

#print axioms Track.reflect
end GapStudy.ThreeSort.Local.Obj
