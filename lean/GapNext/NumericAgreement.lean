import GapNext.NumericUnique

/-! For each fixed external program the uniform evaluator agrees on every internal argument. The primitive-recursion case uses the model's induction, so nonstandard arguments are included. -/
namespace GapStudy.GapNext.Ceiling.Numeric
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Formula Function
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {D : (N → Prop) → Prop} {σ : ℕ → N} {ζ : ℕ → N → Prop}
  {i j k n x y z : ℕ} {c d : Code}


open Geo Denumerable
section
variable [LinearOrder N] [Zero N] (A : RawModel W) (h : Genuine A.toRaw) (e : Equations A.toRaw)

def Match (R : Raw W) (c : Code) :=
  ∀ x y, Run R (num R (indexOf c)) x y ↔ R.run c x y

include h e

theorem recurse (p : Match A.toRaw c) (q : Match A.toRaw d) : Match A.toRaw (.prec c d) := by
  let R := A.toRaw
  let X := num R (indexOf c)
  let Y := num R (indexOf d)
  let P := num R (indexOf (.prec c d))
  have pre : build R 5 (R.pair X Y)=P := h.prec_code c d
  intro b y
  obtain ⟨x,i,rfl⟩ : ∃ x i, R.pair x i=b := ⟨_,_,R.pair_unpair b⟩
  let f (i : N) := ∀ z, Run R P (R.pair x i) z ↔ R.run (.prec c d) (R.pair x i) z
  have g : Ad A.M f := by
    unfold f
    apply A.M.all (p:=fun i z => Run R P (R.pair x i) z ↔ R.run (.prec c d) (R.pair x i) z)
    intro u v a b
    have t : Fn A.M (fun i => R.pair x (u i)) := by
      unfold R
      rw [A.p]
      exact (A.M.K _).pair a
    have s : Fn A.M (fun i => R.pair P (R.pair x (u i))) := by
      unfold R at t ⊢
      rw [A.p] at t ⊢
      exact (A.M.K _).pair t
    have r := A.relation runId s b
    have l := A.run_def (.prec c d) t b
    exact ((r.imp l).and (l.imp r)).of_eq (fun _ => iff_iff_implies_and_implies.symm)
  suffices ∀ i, f i from this i y
  apply A.M.ind g
  · intro z
    have z' : (0:N)=R.zero := A.z.symm
    rw [z',←pre,e.2.2.1.1,p,R.prec_zero]
  intro i ih z
  have s : A.M.S=R.S := A.s.symm
  rw [s,←pre,e.2.2.1.2,pre,R.prec_succ]
  exact exists_congr fun _ => and_congr (ih _) (q _ _)

theorem works (c : Code) : Match A.toRaw c := by
  induction c with
  | zero => exact fun x y => (e.1.1 x y).trans (A.zero_eq x y).symm
  | succ => exact fun x y => (e.1.2.1 x y).trans (A.succ_eq x y).symm
  | left => exact fun x y => (e.1.2.2.1 x y).trans (A.left_eq x y).symm
  | right => exact fun x y => (e.1.2.2.2 x y).trans (A.right_eq x y).symm
  | pair c d ih jh =>
    intro x y
    rw [←h.pair_code,e.2.1.1,A.pair_eq]
    exact exists_congr fun _ => exists_congr fun _ =>
      and_congr (ih _ _) (and_congr (jh _ _) Iff.rfl)
  | comp c d ih jh =>
    intro x y
    rw [←h.comp_code,e.2.1.2,A.comp_eq]
    exact exists_congr fun _ => and_congr (jh _ _) (ih _ _)
  | prec c d ih jh => exact recurse A h e ih jh
  | rfind' c ih =>
    intro x y
    obtain ⟨a,m,rfl⟩ : ∃ a m, A.pair a m=x := ⟨_,_,A.pair_unpair x⟩
    rw [←seek_code,e.2.2.2,A.rfind_eq]
    exact and_congr Iff.rfl (and_congr (ih _ _) (forall_congr' fun _ =>
      imp_congr_right fun _ => imp_congr_right fun _ =>
        exists_congr fun _ => and_congr (ih _ _) Iff.rfl))

end

theorem dispatch [Nonempty N] (m : ModelOf paBase W D) (e : Equations R) (c : Code) :
    Match R c := by
  obtain ⟨q,o,z,s,p,_⟩ := m.pa
  obtain ⟨_,v⟩ := m.existsSet
  obtain ⟨_,_,A,_⟩ := RawModel.of_raw q o z s p (m.ti_with v)
  obtain rfl := unique A.toRaw R
  exact works A (good m _) e c

def read (R : Raw W) (k x y : N) := Run R k (R.pair x y) (R.S R.zero)

theorem read_fixed [Nonempty N] (m : ModelOf paBase W D) (e : Equations R)
    (i : ℕ) (x y : N) : read R (num R i) x y ↔ W i x y := by
  have h := dispatch m e (ofNat Code i) (R.pair x y) (R.S R.zero)
  rw [←R.test,indexOf,encode_ofNat] at h
  exact h

#print axioms read_fixed
end GapStudy.GapNext.Ceiling.Numeric
