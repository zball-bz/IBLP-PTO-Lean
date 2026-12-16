import YNext.Colours

/-! An outgoing hot link at i represents the incoming hot edge of
its child. In particular, the inequality at a pending edge is weak,
whereas the deadline on an actual vertex is strict. -/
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


variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l : B.O} {i j k r p q : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}


def PointOK (m : ℕ) (s : B.O) (i : B.N) :=
    Tone (stamp m s i) (slot B.A (sheet s) i) ∧
    ((i=0 ∨ start B.A (sheet s) i) → Origin (stamp m s i))

def LineOK (m : ℕ) (s : B.O) (i j : B.N) :=
    (start B.A (sheet s) j → (stamp m s i).owner<(stamp m s j).owner) ∧
    (¬start B.A (sheet s) j → Adj (stamp m s i) (stamp m s j))

structure LinkOK (m : ℕ) (s : B.O) (i : B.N) : Prop where
  cont : ¬start B.A (sheet s) (e B.A (sheet s) i)
  early : (stamp m s (e B.A (sheet s) i)).owner<(stamp m s i).owner
  band : (stamp m s (Arith.Moves.p B.A (sheet s) i)).band=(stamp m s i).band
  slot : (stamp m s (Arith.Moves.p B.A (sheet s) i)).slot=(stamp m s i).slot
  red : (stamp m s i).slot=0 →
    (stamp m s i).digit≤(stamp m s (Arith.Moves.p B.A (sheet s) i)).digit
  child : ∀ j, edge B.A (sheet s) i j →
    (stamp m s (rho B.A (sheet s) i)).digit≤(stamp m s j).digit

structure Lawful (m : ℕ) (s : B.O) : Prop where
  framed : Framed m s
  live : Live B.A (sheet s)
  normal : Normalize B.A (sheet s)
  node : ∀ i, listed s i → PointOK m s i
  edge : ∀ i j, Arith.Moves.edge B.A (sheet s) i j → LineOK m s i j
  link : ∀ i, listed s i → hot B.A (sheet s) i → LinkOK m s i

def Under (U : Moment B (m+1)) (s : B.O) :=
  (∀ i, listed s i → stamp m s i<U) ∧
    (hot B.A (sheet s) (tip B.A (sheet s)) →
      Bound (stamp m s (tip B.A (sheet s)))
        (stamp m s (rho B.A (sheet s) (tip B.A (sheet s)))) U)

def Fits (U : Moment B (m+1)) (s : B.O) := Lawful m s ∧ Under U s

theorem view_PointOK (h : Object B Γ u) (p : Number B Γ x) (m : ℕ) :
    Def B.H Γ (fun z => PointOK m (u z) (x z)) := by
  unfold PointOK
  inside_form

theorem view_LineOK (h : Object B Γ u) (p : Number B Γ x) (q : Number B Γ y) (m : ℕ) :
    Def B.H Γ (fun z => LineOK m (u z) (x z) (y z)) := by
  unfold LineOK
  inside_form

theorem view_LinkOK (h : Object B Γ u) (p : Number B Γ x) (m : ℕ) :
    Def B.H Γ (fun z => LinkOK m (u z) (x z)) := by
  have z : Def B.H Γ (fun a =>
    ¬start B.A (sheet (u a)) (e B.A (sheet (u a)) (x a)) ∧
    (stamp m (u a) (e B.A (sheet (u a)) (x a))).owner<(stamp m (u a) (x a)).owner ∧
    (stamp m (u a) (Arith.Moves.p B.A (sheet (u a)) (x a))).band=(stamp m (u a) (x a)).band ∧
    (stamp m (u a) (Arith.Moves.p B.A (sheet (u a)) (x a))).slot=(stamp m (u a) (x a)).slot ∧
    ((stamp m (u a) (x a)).slot=0 →
      (stamp m (u a) (x a)).digit≤(stamp m (u a) (Arith.Moves.p B.A (sheet (u a)) (x a))).digit) ∧
    ∀ j, edge B.A (sheet (u a)) (x a) j →
      (stamp m (u a) (rho B.A (sheet (u a)) (x a))).digit≤(stamp m (u a) j).digit) := by
    inside_form
  exact z.congr fun _ =>
    ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun t => ⟨t.cont,t.early,t.band,t.slot,t.red,t.child⟩⟩

theorem view_Lawful (h : Object B Γ u) (m : ℕ) :
    Def B.H Γ (fun z => Lawful m (u z)) := by
  have z : Def B.H Γ (fun a => Framed m (u a) ∧ Live B.A (sheet (u a)) ∧
      Normalize B.A (sheet (u a)) ∧ (∀ i, listed (u a) i → PointOK m (u a) i) ∧
      (∀ i j, edge B.A (sheet (u a)) i j → LineOK m (u a) i j) ∧
      (∀ i, listed (u a) i → hot B.A (sheet (u a)) i → LinkOK m (u a) i)) := by
    inside_form
  exact z.congr fun _ =>
    ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun t => ⟨t.framed,t.live,t.normal,t.node,t.edge,t.link⟩⟩

theorem view_Under (a : Seen B Γ t₁) (h : Object B Γ u) :
    Def B.H Γ (fun z => Under (t₁ z) (u z)) := by
  unfold Under
  inside_form

theorem view_Fits (a : Seen B Γ t₁) (h : Object B Γ u) :
    Def B.H Γ (fun z => Fits (t₁ z) (u z)) :=
  (view_Lawful h m).and (view_Under a h)

#print axioms view_Fits
end
end YNext.Inside.Language
