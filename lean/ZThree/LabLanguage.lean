import ZThree.ObservedProgram

/-!
One definition for each bounded test, with three simultaneous
checks. It compiles into the actual interior language, has a
uniform Delta-one name at any endpoint, and is absolute between
every fixed position and the top reading on old arguments.
-/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G : Obj D} {X Y Z : Type} {τ : Input D X} {υ : Input D Y}
    {Γ Δ : Engine.Context W K P G} {π : Y → X} {ρ : Γ.domain → X}
    {H : Gauge W K P G}

abbrev Check (W : Scope D) (K : Space D) (P : Obj D) (X : Type) :=
  Generic W K P → Query → Obj D → X → Prop

noncomputable abbrev top (D : Basis M) [OrderedBasis D] := natObj D D.B.zero

def Readable (Γ : Engine.Context W K P G) (τ : Input D X) (ρ : Γ.domain → X) :=
  ∀ x ∈ τ, Engine.Term Γ (x ∘ ρ)

theorem Readable.comp {σ : Δ.domain → Γ.domain} (m : Readable Γ τ ρ)
    (b : Engine.Pull Δ Γ σ) : Readable Δ τ (ρ ∘ σ) :=
  fun _ t => (m _ t).comp b

theorem Readable.bind {y : Γ.domain → Obj D} (m : Readable Γ τ ρ)
    (k : Engine.Term Γ y) : Readable Γ (extra τ) (fun u => (ρ u,y u)) := by
  rintro _ (rfl|⟨x,rfl⟩)
  · exact k
  exact m _ x.property

structure Statement (H : Gauge W K P G) (τ : Input D X) (R : Check W K P X) : Prop where
  name : ∀ φ, Named (extra τ) (fun v w => R v φ w.2 w.1)
  same : ∀ (v : Generic W K P) (φ : Query) ⦃A⦄, W.has (ordinal A) →
    FixedPos W K (ordinal A) → ∀ x, WithinSet (level A) τ x →
    (R v φ (ordinal A) x ↔ R v φ (top D) x)
  localAt : ∀ {Γ : Engine.Context W K P G} {s : Γ.domain → Engine.Frame W K P G},
    Engine.Indexed Γ s → ∀ (ρ : Γ.domain → X), Readable Γ τ ρ →
      Engine.Observed Γ (fun v u => R v (s u).stamp (ordinal (s u).stage) (ρ u))

variable {R S : Check W K P X}

namespace Statement

theorem supported (d : Statement H τ R) (v : Generic W K P) (φ : Query)
    {b : X → Obj D} (m : Mark W τ b) :
    v.Supported τ (fun z => R v φ (b z) z) :=
  ((d.name φ).supported v).comp ((Subst.refl W τ).bind m)

theorem congr (d : Statement H τ R)
    (q : ∀ (v : Generic W K P) (φ : Query) (b : Obj D), W.has b →
      ∀ z, Active W τ z → (R v φ b z ↔ S v φ b z)) :
    Statement H τ S := by
  refine ⟨fun φ => (d.name φ).congr fun _ a v => q v φ _ a.right _ a.left,?_,?_⟩
  · intro v φ A h t x m
    have p := m.active (Scope.lower_level h)
    exact (q v φ _ h _ p).symm.trans ((d.same v φ h t x m).trans (q v φ _ H.numbers.zero _ p))
  intro Γ s e f g
  refine (d.localAt e f g).congr ?_
  intro v z
  apply q _ _ _ (s z).bound
  intro a m
  have t := (g a m).inside z
  rw [e] at t
  exact Scope.down (Scope.lower_level (s z).bound) ((mem_level _ _).mpr t)

theorem comp (d : Statement H τ R) (f : Route υ τ π) :
    Statement H υ (fun v φ b z => R v φ b (π z)) :=
  ⟨fun φ => (d.name φ).comp (f.subst W).up,
    fun v φ _ h t _ m => d.same v φ h t _ fun _ q => m _ (f q),
    fun e ρ m => d.localAt e (π ∘ ρ) fun _ q => m _ (f q)⟩

theorem neg (d : Statement H τ R) : Statement H τ (fun v φ b z => ¬R v φ b z) :=
  ⟨fun φ => (d.name φ).neg,fun v φ _ h t _ m => not_congr (d.same v φ h t _ m),
    fun e _ m => (d.localAt e _ m).neg⟩

theorem and (d : Statement H τ R) (k : Statement H τ S) :
    Statement H τ (fun v φ b z => R v φ b z ∧ S v φ b z) :=
  ⟨fun φ => (d.name φ).conj (k.name φ),
    fun v φ _ h t _ m => and_congr (d.same v φ h t _ m) (k.same v φ h t _ m),
    fun e _ m => (d.localAt e _ m).and (k.localAt e _ m)⟩

theorem or (d : Statement H τ R) (k : Statement H τ S) :
    Statement H τ (fun v φ b z => R v φ b z ∨ S v φ b z) :=
  (d.neg.and k.neg).neg.congr fun _ _ _ _ _ _ => by tauto

theorem imp (d : Statement H τ R) (k : Statement H τ S) :
    Statement H τ (fun v φ b z => R v φ b z → S v φ b z) :=
  (d.and k.neg).neg.congr fun _ _ _ _ _ _ => by tauto

theorem iff (d : Statement H τ R) (k : Statement H τ S) :
    Statement H τ (fun v φ b z => R v φ b z ↔ S v φ b z) :=
  ((d.imp k).and (k.imp d)).congr fun _ _ _ _ _ _ => iff_iff_implies_and_implies.symm
end Statement

#print axioms Statement.congr
#print axioms Statement.and
end GapStudy.ThreeSort.Local.Obj.Lab
