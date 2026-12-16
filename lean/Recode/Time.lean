import ThreeSort.Primitive
import Mathlib.Computability.Primrec.List

/-! Attach a canonical time bound to each number. A comparison then
uses the sum of the two bounds. Invalid names lie outside the domain. -/
namespace GapStudy.Recode
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
open ThreeSort.Arithmetic.Primitive
open Nat.Partrec
variable (P : Presentation)

def doneAt (u t : ℕ) := (Code.evaln t P.index u).isSome = true
def ready (t x : ℕ) := ∀ u < Nat.pair x x + 1, doneAt P u t
def first (t x : ℕ) := ready P t x ∧ ∀ s<t, ¬ready P s x
def valid (i : ℕ) := first P i.unpair.2 i.unpair.1
def before (i j : ℕ) := Code.evaln (i.unpair.2 + j.unpair.2) P.index
  (Nat.pair i.unpair.1 j.unpair.1) = some 1

theorem done_pr : PrimrecRel (doneAt P) :=
  Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.snd.pair (Primrec.const P.index)).pair Primrec.fst))) (Primrec.const true)

theorem ready_pr : PrimrecRel (ready P) :=
  (done_pr P).forall_lt.comp (Primrec.succ.comp (Primrec₂.natPair.comp Primrec.snd Primrec.snd))
    Primrec.fst

theorem valid_pr : PrimrecPred (valid P) :=
  let t := Primrec.snd.comp Primrec.unpair
  let x := Primrec.fst.comp Primrec.unpair
  ((ready_pr P).comp t x).and ((ready_pr P).not.forall_lt.comp t x)

theorem before_pr : PrimrecRel (before P) :=
  let t := Primrec.snd.comp Primrec.unpair
  let x := Primrec.fst.comp Primrec.unpair
  Primrec.eq.comp (Code.primrec_evaln.comp
    (((Primrec.nat_add.comp (t.comp Primrec.fst) (t.comp Primrec.snd)).pair (Primrec.const P.index)).pair
      (Primrec₂.natPair.comp (x.comp Primrec.fst) (x.comp Primrec.snd)))) (Primrec.const (some 1))

theorem done_mono {u s t : ℕ} (e : s ≤ t) (q : doneAt P u s) : doneAt P u t := by
  obtain ⟨v,d⟩ := Option.isSome_iff_exists.mp q
  exact Option.isSome_iff_exists.mpr ⟨v,Code.evaln_mono e d⟩

theorem ready_exists (x : ℕ) : ∃ t, ready P t x := by
  suffices f : ∀ n, ∃ t, ∀ u < n, doneAt P u t from f _
  intro n
  induction n with
  | zero => exact ⟨0,fun _ b => (Nat.not_lt_zero _ b).elim⟩
  | succ n ih =>
    obtain ⟨s,d⟩ := ih
    have : ∃ v, v ∈ P.index.eval n := by
      obtain ⟨a,b,rfl⟩ : ∃ a b, Nat.pair a b=n := ⟨_,_,Nat.pair_unpair n⟩
      rw [P.computes]
      exact ⟨_,Part.mem_some _⟩
    obtain ⟨v,h⟩ := this
    obtain ⟨t,r⟩ := Code.evaln_complete.mp h
    refine ⟨max s t,?_⟩
    intro i e
    by_cases l : i=n
    · subst i
      exact done_mono _ (Nat.le_max_right _ _) (Option.isSome_iff_exists.mpr ⟨v,r⟩)
    exact done_mono _ (Nat.le_max_left _ _) (d _ (by omega))

theorem onto (x : ℕ) : ∃ i, valid P i ∧ i.unpair.1=x := by
  classical
  let t := Nat.find (ready_exists P x)
  refine ⟨Nat.pair x t,?_,by simp⟩
  simp only [valid,Nat.unpair_pair]
  exact ⟨Nat.find_spec (ready_exists P x),fun s a => Nat.find_min (ready_exists P x) a⟩

theorem unique {i j : ℕ} (s : valid P i) (t : valid P j) (e : i.unpair.1 = j.unpair.1) : i=j := by
  have b : i.unpair.2 = j.unpair.2 := by
    rcases lt_trichotomy i.unpair.2 j.unpair.2 with l|l|l
    · exact (t.2 _ l (by rw [←e]; exact s.1)).elim
    · exact l
    exact (s.2 _ l (by rw [e]; exact t.1)).elim
  exact (Nat.pair_unpair i).symm.trans ((Nat.pair_eq_pair.mpr ⟨e,b⟩).trans (Nat.pair_unpair j))

theorem before_iff {i j : ℕ} (s : valid P i) (t : valid P j) :
    before P i j ↔ P.lt i.unpair.1 j.unpair.1 := by
  have good : doneAt P (Nat.pair i.unpair.1 j.unpair.1) (i.unpair.2+j.unpair.2) := by
    rcases le_total i.unpair.1 j.unpair.1 with l|l
    · apply done_mono P (Nat.le_add_left _ _)
      apply t.1
      exact Nat.lt_succ_of_le ((show StrictMono fun z => Nat.pair z j.unpair.1 from
        fun _ _ h => Nat.pair_lt_pair_left _ h).monotone l)
    apply done_mono P (Nat.le_add_right _ _)
    apply s.1
    exact Nat.lt_succ_of_le ((show StrictMono fun z => Nat.pair i.unpair.1 z from
      fun _ _ h => Nat.pair_lt_pair_right _ h).monotone l)
  obtain ⟨v,b⟩ := Option.isSome_iff_exists.mp good
  have h := Code.evaln_sound (Option.mem_def.mpr b)
  rw [P.computes,Part.mem_some_iff] at h
  rw [before,b,h]
  split <;> simp [*]

#print axioms before_iff
end GapStudy.Recode
