import YNext.TightActive

/-! After the active phases there are only the three final
slots of the preceding band, followed by the finite portion
of the last band that was requested externally. -/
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



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)} {a : Clock.Ord B} {t l₀ : ℕ} {o : Fin 3}


def finitePlace (B : Case n) (b : Fin (m+1)) (t : ℕ) (o : Fin 3) : Moment B (m+1) :=
  ⟨brim B,b,(Clock.small B t).val,o,(Clock.small B t).property.le⟩

def lastPlace (B : Case n) (m : ℕ) (t : ℕ) (o : Fin 3) :=
  finitePlace B (Fin.last m) t o

def horizon (B : Case n) (m t : ℕ) := lastPlace B m t 2

def tailAt (B : Case n) (m : ℕ) : ℕ→Fin 3→Moment B (m+1)
  | 0,j => crown B ⟨m-1,by omega⟩ j
  | t+1,j => lastPlace B m t j

theorem before_tail (l : 0<m) (a : Occurs U) (t : ℕ) (j : Fin 3) :
    U<tailAt B m t j := by
  rcases a with p|⟨p,q⟩
  · apply Moment.early_owner
    cases t <;> exact p
  cases t with
  | zero =>
    rw [tailAt]
    have z := q.within
    rcases lt_or_ge U.band.val (m-1) with e|e
    · exact Moment.early_band q.top e
    have y : U.band.val=m-1 := by omega
    exact Moment.early_digit q.top (Fin.ext y) (z.2 y)
  | succ t => exact Moment.early_band q.top q.within.1

theorem same_tail (B : Case n) (m t : ℕ) : StrictMono (tailAt B m t) := by
  intro i j l
  cases t <;> exact Moment.early_slot rfl rfl rfl l

theorem across_tail (B : Case n) (u : 0<m) (h : t<l₀) (i j : Fin 3) :
    tailAt B m t i<tailAt B m l₀ j := by
  cases l₀ with
  | zero => omega
  | succ q =>
    cases t with
    | zero =>
      refine Moment.early_band rfl ?_
      change m-1<m
      omega
    | succ t =>
      exact Moment.early_digit rfl rfl (Clock.small_strict B (by omega : t<q))

theorem finite_axis (h : a≤(Clock.small B t).val) :
    ∃ i, i≤t ∧ a=(Clock.small B i).val := by
  let y : Stage B := ⟨a,h.trans_lt (Clock.small B t).property⟩
  suffices ∀ v : Stage B, v≤Clock.small B t → ∃ i, i≤t ∧ v=Clock.small B i by
    obtain ⟨i,p,e⟩ := this y h
    exact ⟨i,p,congrArg Subtype.val e⟩
  clear y h
  induction t with
  | zero =>
    intro v q
    exact ⟨0,le_rfl,le_antisymm q (HeadClock.zero_le ..)⟩
  | succ t ih =>
    intro v q
    rcases q.lt_or_eq with l|e
    · obtain ⟨i,p,g⟩ := ih _ ((HeadClock.lt_next_iff B.H _ _).mp l)
      exact ⟨i,by omega,g⟩
    exact ⟨_,le_rfl,e⟩

theorem prev_or_tail (u : 0<m) (y : U<horizon B m t)
    (l : U.band=0 → U.digit=U.owner) :
    Occurs U ∨ ∃ i, i≤t+1 ∧ ∃ j, U=tailAt B m i j := by
  rcases (Canonical.le_height B.H U.owner).lt_or_eq with a|a
  · exact .inl (.inl a)
  change U.owner=brim B at a
  rcases (Fin.le_last U.band).lt_or_eq with b|b
  · change U.band.val<m at b
    rcases (Canonical.le_height B.H U.digit).lt_or_eq with h|h
    · have e : 0<U.band.val := Nat.pos_of_ne_zero fun p => 
        h.ne ((l (Fin.ext p)).trans a)
      exact .inl (placed a h e b)
    rcases lt_or_ge U.band.val (m-1) with k|k
    · exact .inl (closed_placed a h k)
    have v : U.band.val=m-1 := by omega
    exact .inr ⟨0,Nat.zero_le _,U.slot,Moment.equal a (Fin.ext v) h rfl⟩
  have r := Moment.digit_le y.le a b
  obtain ⟨i,p,e⟩ := finite_axis (t:=t) (B:=B) r
  exact .inr ⟨i+1,by omega,U.slot,Moment.equal a b e rfl⟩

#print axioms prev_or_tail
end
end YNext.Inside.Language
