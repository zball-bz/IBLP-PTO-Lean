import YNext.MultiWithin

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}


abbrev Table (B : Case n) [Dimension B] (m : ℕ) := Moment B m → B.O → Prop

def Active (t : Moment B m) := RowRec.Stacked.Live t.index

theorem Lawful.active (a : Lawful m s) (p : listed s i) : Active (stamp m s i) :=
  (a.valid p).2 0

theorem Seen.active (a : Seen B Γ τ) : Def B.H Γ (fun y => Active (τ y)) :=
  (Eval.axis_lt (a.digit 0) a.owner).or (Eval.axis_eq (a.digit 0) (Eval.constAxis (brim B)))

def Until (a : Moment B m) (R : Table B m) : Table B m :=
  fun b x => b<a ∧ Active b ∧ R b x

def Knows (B : Case n) [Dimension B] (Γ : Set (Y→B.U)) (R : Y→Table B m) :=
  ∀ ⦃Z : Type⦄ ⦃Δ : Set (Z→B.U)⦄ (π : Z→Y), Map B.H Δ Γ π →
    ∀ (a : Z→Moment B m) (x : Z→B.O), Seen B Δ a → Term B.H Δ (Clock.slot B ∘ x) →
      Def B.H Δ (fun z => R (π z) (a z) (x z))


structure Script (B : Case n) [Dimension B] (m : ℕ) where
  body : Moment B m→B.O→Table B m→Prop
  small : ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (a : Y→Moment B m) (x : Y→B.O) (R : Y→Table B m),
    Seen B Γ a → Term B.H Γ (Clock.slot B ∘ x) → Knows B Γ R →
      Def B.H Γ (fun y => body (a y) (x y) (R y))


variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}
theorem reading (h : Knows B Γ F) (a : Seen B Γ t₁) (p : Object B Γ u) :
    Def B.H Γ (fun z => F z (t₁ z) (u z)) :=
  useObj p (P:=fun z => F z.1 (t₁ z.1) z.2)
    (h Prod.fst (Map.fst _ _ _) _ Prod.snd (a.comp (Map.fst _ _ _)) (Term.snd _ _ _))

theorem read_comp (h : Knows B Γ F) {π : Z→Y} (t : Map B.H Δ Γ π) :
    Knows B Δ (F ∘ π) := fun _ _ _ q => h _ (t.trans q)


def params (Γ : Set (Y→B.U)) := Γ ∪ Set.range (fun z : B.U => fun _ : Y => z)

omit [Dimension B] in
theorem exposed {P : Y→Prop} (p : Def B.H (params Γ) P) : BoundedDef.Def B.V Γ P := by
  apply p.forget.comp id
  rintro t (h|⟨v,rfl⟩)
  · exact .inl h
  exact BoundedDef.Term.const _

omit [Dimension B] in
theorem available {p : Y→B.U} (a : BoundedDef.Term Γ p) : Term B.H (params Γ) p := by
  rcases a with a|⟨v,e⟩
  · exact .inl (.inl a)
  exact .inl (.inr ⟨_,(funext e).symm⟩)


theorem liftK {X : Type} [Nonempty X] {e : X→B.U} {F : Y×X→Table B (m+1)}
    (h : ∀ z, F z=F (z.1,Classical.arbitrary X))
    (p : Knows B Γ (fun z => F (z,Classical.arbitrary X))) :
    Knows B (up Γ e) F :=
  (funext h).symm ▸ read_comp p (Map.fst B.H _ e)

def Claim (R : Table B (m+1)) (U : Moment B (m+1)) (s : B.O) := R U s

theorem view_Claim (h : Knows B Γ F) (a : Seen B Γ t₁) (p : Object B Γ u) :
    Def B.H Γ (fun z => Claim (F z) (t₁ z) (u z)) := reading h a p

macro "vector_game" : tactic => `(tactic| repeat' (first
  | vector_step
  | assumption
  | (apply liftK;exact fun _ => rfl)))


def OpaqueRead (R : Table B m) :=
  ∃ z : B.U, ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄, Term B.H Γ (fun _=>z) →
    Knows B Γ (fun _ => R)

#print axioms Lawful.active
end
end YNext.Inside.Language.Multi
