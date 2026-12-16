import YNext.Plates

/-! Local constraints on the marked route of a 02 diagram. Slot
one is followed by a new band unless the target starts a new block.
Only the ordinal at the start of a red edge is compared across a
hot exit. -/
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


def Origin (U : Moment B (m+1)) := U.band=0 ∧ U.digit=U.owner ∧ U.slot=0

def Tone (U : Moment B (m+1)) (i : B.N) :=
  (U.slot=0 ∧ i=0) ∨ (U.slot=1 ∧ i=1)

def Red (U V : Moment B (m+1)) :=
  (U.slot=0 ∧ U.band=V.band ∧
    ((V.slot=0 ∧ U.digit<V.digit) ∨ (V.slot=1 ∧ U.digit=V.digit)))

def Jump (U V : Moment B (m+1)) :=
  U.slot=1 ∧ NextBand U.band V.band ∧ V.slot=0

def Adj (U V : Moment B (m+1)) :=
  U.owner=V.owner ∧ (Red U V ∨ Jump U V)

def Bound (U V W : Moment B (m+1)) :=
  U.owner<W.owner ∨ U.owner=W.owner ∧
    (V.band<W.band ∨ V.band=W.band ∧ V.digit≤W.digit)

theorem view_Origin (a : Seen B Γ t₁) : Def B.H Γ (fun z => Origin (t₁ z)) := by
  unfold Origin
  inside_form

theorem view_Tone (a : Seen B Γ t₁) (p : Number B Γ x) :
    Def B.H Γ (fun z => Tone (t₁ z) (x z)) := by
  unfold Tone
  inside_form

theorem view_Adj (a : Seen B Γ t₁) (b : Seen B Γ t₂) :
    Def B.H Γ (fun z => Adj (t₁ z) (t₂ z)) := by
  unfold Adj Red Jump
  inside_form

theorem view_Bound (a : Seen B Γ t₁) (b : Seen B Γ t₂) (c : Seen B Γ t₃) :
    Def B.H Γ (fun z => Bound (t₁ z) (t₂ z) (t₃ z)) := by
  unfold Bound
  inside_form

theorem Tone.zero (h : Tone U i) : U.slot=0 ↔ i=0 := by
  rcases h with ⟨t,rfl⟩|⟨t,rfl⟩ <;> simp [t]

theorem Tone.one (h : Tone U i) : U.slot=1 ↔ i=1 := by
  rcases h with ⟨t,rfl⟩|⟨t,rfl⟩ <;> simp [t]

theorem Tone.ne (h : Tone U i) (l : i≠0) : U.slot=1 :=
  (h.resolve_left (fun e => l e.2)).1

theorem Tone.choose (h : Tone U i) : U.slot=0 ∨ U.slot=1 := h.imp And.left And.left

theorem Tone.physical (a : Tone U i) (b : Tone V j) (e : U.slot=V.slot) : i=j := by
  rcases a.choose with p|p
  · exact (a.zero.mp p).trans (b.zero.mp (e.symm.trans p)).symm
  exact (a.one.mp p).trans (b.one.mp (e.symm.trans p)).symm

theorem Tone.symbolic (a : Tone U i) (b : Tone V j) (e : i=j) : U.slot=V.slot := by
  rcases a with ⟨p,t⟩|⟨p,t⟩
  · exact p.trans (b.zero.mpr (e.symm.trans t)).symm
  exact p.trans (b.one.mpr (e.symm.trans t)).symm

theorem NextBand.lt {i j : Fin (m+1)} (h : NextBand i j) : i<j :=
  Fin.lt_def.mpr (h ▸ Nat.lt_succ_self _)

theorem Adj.incr (a : Adj U V) : U<V := by
  rcases a with ⟨e,⟨p,h,⟨v,t⟩|⟨v,t⟩⟩|⟨_,k,_⟩⟩
  · exact Moment.early_digit e h t
  · exact Moment.early_slot e h t (by rw [p,v]; decide)
  exact Moment.early_band e k.lt

theorem Adj.zero (a : Adj U V) (p : U.slot=0) : Red U V :=
  a.2.resolve_right fun t => by have h := p.symm.trans t.1; contradiction

theorem Adj.one (a : Adj U V) (p : U.slot=1) : Jump U V :=
  a.2.resolve_left fun t => by have h := p.symm.trans t.1; contradiction

theorem Adj.beforeOne (a : Adj U V) (p : V.slot=1) :
    U.slot=0 ∧ U.band=V.band ∧ U.digit=V.digit := by
  rcases a.2 with ⟨u,v,⟨h,_⟩|⟨_,e⟩⟩|⟨_,_,h⟩
  · have := p.symm.trans h;contradiction
  · exact ⟨u,v,e⟩
  have := p.symm.trans h;contradiction

#print axioms Adj.incr
end
end YNext.Inside.Language
