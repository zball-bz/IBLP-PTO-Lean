import Carry.BareOpen
import OneYTruth.Gap.GOne

/-!
Explicit external unions in the original thin calculus.  The positivity
index of a bare cut is n+1, that of an uncollected cut is n+2.
The generic directedness lemma uses implications between *consequences*,
so syntactic inclusion of adjacent axiom sets is unnecessary.
-/
namespace GapStudy
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Thin.Bare
open OmegaY.PTO.Gap.Thin.Bare.Reglue

section Finitary
variable {S : Type} {K : Calculus S} {φ : S} {F : ℕ → Set S}

theorem directed_proof
    (up : ∀ {m n}, m ≤ n → ∀ {ψ}, Derives K (F m) ψ → Derives K (F n) ψ) :
    Derives K (⋃ n, F n) φ ↔ ∃ n, Derives K (F n) φ := by
  constructor
  · intro d
    obtain ⟨s,fin,sub,e⟩ := d.support
    have t : ∃ n, ∀ p ∈ s, Derives K (F n) p := by
      clear e d
      induction s, fin using Set.Finite.induction_on with
      | empty => exact ⟨0,by simp⟩
      | @insert p s _ _ ih =>
        obtain ⟨m,w⟩ := ih ((Set.subset_insert p s).trans sub)
        obtain ⟨n,y⟩ := Set.mem_iUnion.mp (sub (Set.mem_insert p s))
        refine ⟨max m n,?_⟩
        intro u h
        rcases Set.mem_insert_iff.mp h with rfl|r
        · exact up (Nat.le_max_right _ _) (.hyp y)
        exact up (Nat.le_max_left _ _) (w u r)
    obtain ⟨n,h⟩ := t
    exact ⟨n,e.cut h⟩
  rintro ⟨n,d⟩
  exact d.mono (Set.subset_iUnion F n)

theorem union_cut {G : ℕ → Set S}
    (lift : ∀ n, ∃ m, ∀ {ψ}, Derives K (F n) ψ → Derives K (G m) ψ)
    (d : Derives K (⋃ n, F n) φ) : Derives K (⋃ n, G n) φ := by
  apply d.cut
  intro ψ h
  obtain ⟨n,a⟩ := Set.mem_iUnion.mp h
  obtain ⟨m,l⟩ := lift n
  exact (l (.hyp a)).mono (Set.subset_iUnion G m)
end Finitary

abbrev ded := Derives (Readback.thin ∅)
def bareScheme := ⋃ n : ℕ, plus (n+1)
def localScheme := ⋃ n : ℕ, minus (n+1)
def openScheme := ⋃ n : ℕ, loose n

theorem positive_up {m n : ℕ} (l : m ≤ n) {φ : Formula}
    (d : ded (plus (m+1)) φ) : ded (plus (n+1)) φ := by
  apply transfer (fun _ e => plus_pure e) (fun _ e => plus_pure e) _ d
  intro U _ V h
  obtain ⟨M,g⟩ := (plus_models _).mp h
  exact (plus_models _).mpr ⟨M,g.restrict (Nat.succ_pos _) (Nat.succ_le_succ l)⟩

theorem bare_proof (φ : Formula) :
    ded bareScheme φ ↔ ∃ n : ℕ, ded (plus (n+1)) φ :=
  directed_proof (F := fun n => plus (n+1)) (fun le _ => positive_up le)

theorem local_proof (φ : Formula) : ded localScheme φ ↔ ded bareScheme φ := by
  constructor
  · exact union_cut (F:=fun n => minus (n+1)) (G:=fun n => plus (n+1))
      (fun n => ⟨n,fun {_} d => (sentences (Nat.succ_pos n) _).mp d⟩)
  exact union_cut (F:=fun n => plus (n+1)) (G:=fun n => minus (n+1))
    (fun n => ⟨n,fun {_} d => (sentences (Nat.succ_pos n) _).mpr d⟩)

theorem open_proof (φ : Formula) : ded openScheme φ ↔ ded bareScheme φ := by
  constructor
  · intro d
    apply (local_proof φ).mp
    exact union_cut (F:=loose) (G:=fun n => minus (n+1))
      (fun n => ⟨n+1,fun {_} h => (between n _).2 h⟩) d
  exact union_cut (F:=fun n => plus (n+1)) (G:=loose)
    (fun n => ⟨n,fun {_} h => (between n _).1 h⟩)

theorem same_ordinal {A B : Set Formula} (h : ∀ Q, proves A Q ↔ proves B Q) :
    pto A = pto B := by
  have e : types A = types B :=
    Set.ext fun _ => exists_congr fun Q => and_congr (h Q) Iff.rfl
  rw [pto,pto,e]

theorem external_ordinal : pto bareScheme = OneY.PairPTO.alpha := by
  apply le_antisymm
  · apply pto_le
    intro Q d
    obtain ⟨n,h⟩ := (bare_proof _).mp d
    exact (global_strict (Nat.succ_pos n) (Q:=Q) h).le.trans ((alpha_lub 2).1 ⟨n,rfl⟩)
  rw [←finite_sup.2]
  apply ciSup_le
  intro n
  exact pto_le fun Q h => otp_le (Q:=Q) ((bare_proof _).mpr ⟨n,h⟩)

theorem three_unions :
    pto localScheme = OneY.PairPTO.alpha ∧ pto openScheme = OneY.PairPTO.alpha ∧
    pto bareScheme = OneY.PairPTO.alpha :=
  ⟨(same_ordinal fun Q => local_proof (Original.wo Q)).trans external_ordinal,
   (same_ordinal fun Q => open_proof (Original.wo Q)).trans external_ordinal,external_ordinal⟩

theorem scheme_below {Q : Declared.Order} (h : proves bareScheme Q) : Original.proves 0 Q := by
  obtain ⟨n,w⟩ := (bare_proof _).mp h
  exact comparison_G1 (Nat.succ_pos n) w

theorem separates :
    ∃ P : Presentation, NoSearch P.index ∧ Original.proves 0 (Declared.ofFull P) ∧
      ¬ proves bareScheme (Declared.ofFull P) ∧ ¬ proves localScheme (Declared.ofFull P) ∧
      ¬ proves openScheme (Declared.ofFull P) := by
  obtain ⟨P,ns,p,h⟩ := Original.G1_witness
  have no : ¬ proves bareScheme (Declared.ofFull P) := fun d =>
    h.not_ge (((Declared.full_le P).trans (otp_le d)).trans_eq external_ordinal)
  exact ⟨P,ns,p,no,fun e => no ((local_proof _).mp e),fun e => no ((open_proof _).mp e)⟩

theorem strict_ordinal : pto bareScheme < Original.G 1 (by decide) := by
  rw [external_ordinal]
  exact Original.one_y_lt_G1

#print axioms directed_proof
#print axioms bare_proof
#print axioms local_proof
#print axioms open_proof
#print axioms three_unions
#print axioms scheme_below
#print axioms separates
#print axioms strict_ordinal
end GapStudy
