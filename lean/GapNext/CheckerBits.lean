import GapNext.CheckerGate

/-! A single number contains any prescribed finite table of truth values. The standard bound is primitive recursive. In a nonstandard interpretation we only need the append rule. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


def bits (R : Raw W) (b t : N) := R.lookup (R.pair b t)=R.S R.zero

def tails (x i : ℕ) : ℕ := Nat.rec x (fun _ a => a.unpair.2) i

theorem tails_pair (x y i : ℕ) : tails (Nat.pair x y) (i+1)=tails y i := by
  induction i with
  | zero => exact congrArg Prod.snd (Nat.unpair_pair x y)
  | succ i ih => exact congrArg (fun a : ℕ => a.unpair.2) ih

theorem lookup_std (b i : ℕ) :
    Raw.standardModel.lookup (Nat.pair b i)=(tails b i).unpair.1 := by
  let A := Raw.standardModel
  let T := Nat.Partrec.Code.prec .id (.comp .right (.comp .right .right))
  have t : A.run T (Nat.pair b i) (tails b i) := by
    induction i with
    | zero =>
      exact (A.prec_zero _ _ _ _).mpr (by
        rw [Nat.Partrec.Code.id,A.pair_eq]
        exact ⟨_,_,(A.left_eq _ _).mpr rfl,(A.right_eq _ _).mpr rfl,(A.pair_unpair _).symm⟩)
    | succ i ih =>
      apply (A.prec_succ _ _ _ _ _).mpr
      refine ⟨_,ih,(A.comp_eq _ _ _ _).mpr ⟨tails b i,(A.comp_eq _ _ _ _).mpr ⟨A.pair i (tails b i),?_,?_⟩,?_⟩⟩
      · exact (A.right_eq _ _).mpr (A.right_pair _ _).symm
      · exact (A.right_eq _ _).mpr (A.right_pair _ _).symm
      exact (A.right_eq _ _).mpr rfl
  have q : A.lookup (A.pair b i)=(tails b i).unpair.1 :=
    ((A.lookup_graph _ _).mp ((A.graph _ _ _).mpr
      ((A.comp_eq _ _ _ _).mpr ⟨_,t,(A.left_eq _ _).mpr rfl⟩))).symm
  exact q

theorem bit_std (b i : ℕ) : bits Raw.standardModel b i ↔ (tails b i).unpair.1=1 := by
  have q := lookup_std b i
  change Raw.standardModel.lookup (Nat.pair b i)=1 ↔ _
  rw [q]

theorem bits_pr : PrimrecRel (bits Raw.standardModel) := by
  have t : Primrec₂ tails := Primrec.nat_rec (g:=fun _ (p : ℕ × ℕ) => p.2.unpair.2) Primrec.id
    ((Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))).to₂)
  refine PrimrecPred.of_eq (Primrec.eq.comp (Primrec.fst.comp
    (Primrec.unpair.comp (t.comp Primrec.fst Primrec.snd))) (Primrec.const 1)) ?_
  exact fun p => (bit_std p.1 p.2).symm

def cap (m : ℕ) : ℕ := Nat.rec 1 (fun _ a => Nat.pair 1 a) m

theorem cap_pr : Primrec cap :=
  (Primrec.nat_rec (g:=fun _ t => Nat.pair 1 t.2)
    (Primrec.const 1) ((Primrec₂.natPair.comp (Primrec.const 1)
      (Primrec.snd.comp Primrec.snd)).to₂)).comp Primrec.id Primrec.id

theorem pack (P : ℕ → Prop) (m : ℕ) :
    ∃ b, b<cap m ∧ ∀ i, i<m → (bits Raw.standardModel b i ↔ P i) := by
  classical
  induction m generalizing P with
  | zero => exact ⟨0,Nat.zero_lt_one,by intros;omega⟩
  | succ m ih =>
    obtain ⟨b,l,v⟩ := ih (fun i => P (i+1))
    let x := if P 0 then 1 else 0
    have w : Nat.pair x b≤Nat.pair 1 b := by
      unfold x
      split
      · exact le_rfl
      exact (Nat.pair_lt_pair_left _ Nat.zero_lt_one).le
    refine ⟨Nat.pair x b,w.trans_lt (Nat.pair_lt_pair_right _ l),?_⟩
    intro i e
    rw [bit_std]
    cases i with
    | zero =>
      change (Nat.pair x b).unpair.1=1 ↔ _
      rw [Nat.unpair_pair]
      simp [x]
    | succ i =>
      rw [tails_pair,←bit_std]
      exact v i (Nat.lt_of_succ_lt_succ e)

#print axioms pack
end GapStudy.GapNext.Ceiling.Checker
