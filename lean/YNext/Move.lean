import YNext.Trails
import PanelA.Unique

/-! Single trials. The assignment on an inserted interval uses its
closed destination rho. The same values on every intervening relay
are then a consequence, not an additional choice. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l : B.O} {i j k r p q : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}


def Mirrors (U V W : Moment B (m+1)) :=
  W.owner=U.owner ∧ W.band=V.band ∧ W.digit=V.digit ∧ W.slot=V.slot

def Keeps (m : ℕ) (s : B.O) (k : B.N) (d : B.O) :=
  ∀ i, listed s i → i<P B.A k → stamp m d (φ B.A k i)=stamp m s i

def Offer (m : ℕ) (s : B.O) (k : B.N) (d : B.O) :=
  Gate B.A k (sheet s) ∧ Supply B.A k (sheet s) (sheet d) ∧ Keeps m s k d

def Moved (m : ℕ) (s : B.O) (k : B.N) (d : B.O) :=
  ∀ i, listed s i → stamp m d (φ B.A k i)=stamp m s i

def Copies (m : ℕ) (k : B.N) (g d : B.O) :=
  ∀ i, i<φ B.A k (P B.A k) → listed d i → stamp m d i=stamp m g i

def Fill (m : ℕ) (s : B.O) (k : B.N) (d : B.O) :=
  ∀ i, listed s i → P B.A k≤ i → hot B.A (sheet s) i →
    ∀ j, 0<j → j≤width B.A k (sheet s) (sheet d) i →
      Mirrors (stamp m s i)
        (stamp m d (part B.A k (sheet s) (sheet d) (rho B.A (sheet s) i) j))
        (stamp m d (φ B.A k i+j))

structure Use (m : ℕ) (s : B.O) (k : B.N) (g d : B.O) : Prop where
  step : Step B.A (sheet s) k (sheet g) (sheet d)
  legal : Lawful m d
  low : Copies m k g d
  old : Moved m s k d
  put : Fill m s k d

theorem view_Mirrors (a : Seen B Γ t₁) (b : Seen B Γ t₂) (c : Seen B Γ t₃) :
    Def B.H Γ (fun y => Mirrors (t₁ y) (t₂ y) (t₃ y)) := by
  unfold Mirrors
  inside_form

theorem view_Keeps (a : Object B Γ u) (p : Number B Γ x) (b : Object B Γ v) (m : ℕ) :
    Def B.H Γ (fun y => Keeps m (u y) (x y) (v y)) := by
  unfold Keeps
  inside_form

theorem view_Offer (a : Object B Γ u) (p : Number B Γ x) (b : Object B Γ v) (m : ℕ) :
    Def B.H Γ (fun y => Offer m (u y) (x y) (v y)) := by
  unfold Offer
  inside_form

theorem view_Moved (a : Object B Γ u) (p : Number B Γ x) (b : Object B Γ v) (m : ℕ) :
    Def B.H Γ (fun y => Moved m (u y) (x y) (v y)) := by
  unfold Moved
  inside_form

theorem view_Copies (p : Number B Γ x) (a : Object B Γ u) (b : Object B Γ v) (m : ℕ) :
    Def B.H Γ (fun y => Copies m (x y) (u y) (v y)) := by
  unfold Copies
  inside_form

theorem view_Fill (a : Object B Γ u) (p : Number B Γ x) (b : Object B Γ v) (m : ℕ) :
    Def B.H Γ (fun y => Fill m (u y) (x y) (v y)) := by
  unfold Fill
  inside_form

theorem view_Use (a : Object B Γ u) (p : Number B Γ x) (b : Object B Γ v)
    (c : Object B Γ w) (m : ℕ) :
    Def B.H Γ (fun y => Use m (u y) (x y) (v y) (w y)) := by
  have z : Def B.H Γ (fun y =>
    Step B.A (sheet (u y)) (x y) (sheet (v y)) (sheet (w y)) ∧ Lawful m (w y) ∧
    Copies m (x y) (v y) (w y) ∧ Moved m (u y) (x y) (w y) ∧ Fill m (u y) (x y) (w y)) := by
    inside_form
  exact z.congr fun _ => ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun t => ⟨t.step,t.legal,t.low,t.old,t.put⟩⟩

#print axioms view_Use
end
end YNext.Inside.Language
