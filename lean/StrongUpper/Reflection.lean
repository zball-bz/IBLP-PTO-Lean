import StrongUpper.Hull

/-! Each existential subexpression gives one binary witness
requirement, with the ordinal parameter and current argument
packed in the first component. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}

abbrev Domain (c : B.O) := fun x : B.O => Mem B.rel x c

theorem raw_eq {z : Y→B.U} (a : Object B Γ x) (v : Term B.H Γ z) :
    Def B.H Γ (fun y => (x y).val=z y) :=
  useObj a (Def.eq (Term.snd _ _ (slot B)) (v.fst _))

def Condition (B : Scene) (P : B.O→B.O→B.O→Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄, Rich B Γ → ∀ t x y : Y→B.O, Object B Γ t →
    Object B Γ x → Object B Γ y → Def B.H Γ (fun z => P (t z) (x z) (y z))

def capture (P : B.O→B.O→B.O→Prop) (u v : B.U) :=
  ∃ t x y, (box t x).val=u ∧ y.val=v ∧ P t x y

theorem Condition.small {P : B.O→B.O→B.O→Prop} (d : Condition B P) :
    HeadClock.Small₂ B.V (capture P) := by
  intro Y Γ f g h k
  have x : Term B.H (enlarged Γ) f := .inl h
  have y : Term B.H (enlarged Γ) g := .inl k
  refine external (exObj ?_)
  intro Z Δ π j t e
  refine exObj ?_
  intro Q Λ ρ a u m
  refine exObj ?_
  intro J Θ σ b v n
  have p := j.trans (a.trans b)
  have r := e.comp _ (a.trans b)
  have s := m.comp _ b
  exact (raw_eq (code_box r s) (p.term x)).and
    ((raw_eq n (p.term y)).and (d ((rich _).comp p) _ _ _ r s n))

theorem Condition.close {P : B.O→B.O→B.O→Prop} (d : Condition B P) :
    Often B (fun c => ∀ t x, Domain c t → Domain c x → (∃ y, P t x y) →
      ∃ y, Domain c y ∧ P t x y) := by
  refine (Often.one ⟨_,d.small⟩).weaken ?_
  rintro c h m t x u v ⟨y,e⟩
  obtain ⟨_,q,t',x',y',a,rfl,w⟩ := m _ (h.pair t x u v)
    ⟨y.val,(B.H.old _).mp y.property,t,x,y,rfl,rfl,e⟩
  obtain ⟨rfl,rfl⟩ := box_same (show box t' x'=box t x from Subtype.ext a)
  exact ⟨y',q,w⟩

def Uniform (B : Scene) (F : B.O → Table B m) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄, Rich B Γ →
    ∀ t : Y→B.O, Object B Γ t → Known B Γ (F ∘ t)

def Reflect (F : B.O → Table B m) (p : Expr B m) (c : B.O) :=
  ∀ t x, Domain c t → Domain c x → (p.read (Domain c) (F t) x ↔ p.eval (F t) x)

theorem Expr.reflect {F : B.O → Table B m} (p : Expr B m) (h : Uniform B F) :
    Often B (Reflect F p) := by
  induction p with
  | atom | ask => exact Often.always fun _ _ _ _ _ _ => Iff.rfl
  | neg _ ih => exact ih.weaken fun _ _ y _ _ u v => not_congr (y _ _ u v)
  | both _ _ ih jh =>
    exact (ih.and jh).weaken fun _ _ y _ _ u v =>
      and_congr (y.1 _ _ u v) (y.2 _ _ u v)
  | over T d p ih =>
    have l : Condition B (fun t x y => T x y ∧ p.eval (F t) y) :=
      fun _ _ r t x y e u v => (d _ _ u v).and (p.known (plain_true B) (h r _ e) v)
    refine (ih.and l.close).weaken ?_
    rintro c _ ⟨a,m⟩ t x w q
    constructor
    · rintro ⟨y,j,b,u⟩
      exact ⟨y,trivial,b,(a t y w j).mp u⟩
    rintro ⟨y,_,g,b⟩
    obtain ⟨u,j,k,s⟩ := m t x w q ⟨y,g,b⟩
    exact ⟨u,j,k,(a t u w j).mpr s⟩

#print axioms Expr.reflect
end
end GapStudy.GapNext.StrongUpper
