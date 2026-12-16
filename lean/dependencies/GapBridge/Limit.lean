import GapBridge.SumUpper
import GapBridge.OneY

/-!
# An explicit arithmetic hierarchy at each seed

Take the ordered sum of the finite fair orders with a new greatest
element. Each subsequent comparison is the sum of all finite towers
of coefficient orders over the previous one, again with a greatest
element. Only external natural heights are used in the scheme.
-/
namespace OmegaY.PTO.Gap.Scale
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second
open Ordinal
open scoped Ordinal
open Tower (RelN tower)
noncomputable section

theorem epsilon_succ (x : Ordinal.{0}) :
    epsilonAbove (Order.succ x)=epsilonAbove x := by
  have d : 0<epsilonAbove x := lt_of_le_of_lt bot_le (epsilonAbove_lt _)
  have a : Order.succ x<epsilonAbove x := by
    have q := isSuccLimit_opow_left isSuccLimit_omega0 d.ne'
    rw [epsilonAbove_fixed] at q
    exact q.succ_lt (epsilonAbove_lt _)
  exact le_antisymm (epsilonAbove_le a (epsilonAbove_fixed _))
    (epsilonAbove_le ((Order.lt_succ x).trans (epsilonAbove_lt _)) (epsilonAbove_fixed _))

structure Program where
  P : Presentation
  pr : PrimrecRel P.lt
  ns : NoSearch P.index

def fromRel (L : RelN) [IsWellOrder ℕ L] (p : PrimrecRel L) : Program where
  P := (Power.build L p).choose
  pr := (Power.build L p).choose_spec.2.symm ▸ p
  ns := (Power.build L p).choose_spec.1

theorem fromRel_eq (L : RelN) [IsWellOrder ℕ L] (p : PrimrecRel L) :
    (fromRel L p).P.lt=L := (Power.build L p).choose_spec.2

theorem fromRel_type (L : RelN) [IsWellOrder ℕ L] (p : PrimrecRel L) :
    (fromRel L p).P.otp=type L := by
  have u (P : Presentation) (e : P.lt=L) : P.otp=type L := by
    cases P;cases e;rfl
  exact u _ (fromRel_eq L p)

def beginAt (d : ℕ) := fromRel (ParamSum.cmp d) (ParamSum.cmp_pr d)

def up (A : Program) : Program :=
  letI := A.P.wo
  fromRel (BlockSum.cmp (tower A.P.lt)) (BlockSum.cmp_pr _ (Tower.block_pr A.pr))

def sequence (d : ℕ) : ℕ → Program
  | 0 => beginAt d
  | n+1 => up (sequence d n)

theorem begin_type (d : ℕ) : (beginAt d).P.otp = Order.succ (b (d+1)) := by
  have fix : ω ^ b (d+1) = b (d+1) := by rw [←Final.scale_eq seven];exact Fair.scale_fixed _
  rw [beginAt,fromRel_type]
  exact le_antisymm (BlockSum.from_blocks (Fair.Lt d)
      ((omega_otp (Fair.Sum.presentation d)).trans_eq (Dynamic.sum_type d) |>
        lt_of_lt_of_le omega0_pos) fix (fixed_fair_lt d))
    (Order.succ_le_iff.mpr (ParamSum.lower d))

theorem stage_proof (A : Program) (n : ℕ) :
    ∃ T : Program, T.P.lt=tower A.P.lt n ∧ Proven arithmeticTruth {wo A.P.index} T.P := by
  letI := A.P.wo
  induction n with
  | zero => exact ⟨A,rfl,.hyp rfl⟩
  | succ n ih =>
    obtain ⟨P,e,p⟩ := ih
    letI := P.P.wo
    letI := Power.ordered P.P.lt
    let T := fromRel (Power.cmp P.P.lt) (Power.cmp_pr P.pr)
    have q : T.P.lt = Power.cmp P.P.lt := fromRel_eq _ _
    refine ⟨T,q.trans (congrArg Power.cmp e),?_⟩
    apply complete
    intro N _ W D non base hyp
    obtain ⟨X,hp⟩ := non
    have l : Induct D (W (indexOf P.P.index)) := (real_inductionOn _ _ _).mp
      (sound p base hyp (fun _ => Classical.arbitrary N) (fun _ => X) (fun _ => hp))
    exact induction_valid (Power.ti P.pr (standard_order P.P) ((standard_order T.P).trans q)
      ⟨⟨X,hp⟩,base⟩ l)

theorem before (A : Program) (n : ℕ) :
    letI := A.P.wo
    type (tower A.P.lt n)<epsilonAbove A.P.otp := by
  letI := A.P.wo
  obtain ⟨T,e,p⟩ := stage_proof A n
  have eq : T.P.otp = type (tower A.P.lt n) := by
    have u (Q : Presentation) (l : Q.lt=tower A.P.lt n) :
        Q.otp=type (tower A.P.lt n) := by cases Q;cases l;rfl
    exact u _ e
  obtain ⟨Q,_,_,v,l⟩ := Power.first_above T.pr p
  have h := single_upper truth_correct A.P (show Q.otp ∈ spectrum arithmeticTruth {wo A.P.index}
    from ⟨Q,v,rfl⟩)
  rw [←eq]
  exact (Order.succ_le_iff.mp l).trans_le h

theorem up_type (A : Program) {x : Ordinal.{0}} (a : A.P.otp=Order.succ x) :
    (up A).P.otp=Order.succ (epsilonAbove x) := by
  letI := A.P.wo
  have e : (up A).P.otp=type (BlockSum.cmp (tower A.P.lt)) := fromRel_type _ _
  have h := before A
  rw [a,epsilon_succ] at h
  rw [e]
  exact le_antisymm (BlockSum.from_blocks _ (lt_of_le_of_lt bot_le (epsilonAbove_lt _))
    (epsilonAbove_fixed _) h)
    (Order.succ_le_iff.mpr (Tower.above (B:=A.P.lt) ((Order.lt_succ _).trans_eq a.symm)))

theorem stage (d n : ℕ) : (sequence d n).P.otp=Order.succ (epsilonAbove^[n] (b (d+1))) := by
  induction n with
  | zero => exact begin_type d
  | succ n ih => rw [sequence,Function.iterate_succ_apply'];exact up_type _ ih

def ax (d n : ℕ) := wo (sequence d n).P.index
def scheme (d : ℕ) := Set.range (ax d)

theorem finite_exact (d n : ℕ) :
    woPTO aca₀ {ax d n} = epsilonAbove^[n+1] (b (d+1)) ∧
    woPTO strongBase {ax d n} = epsilonAbove^[n+1] (b (d+1)) := by
  have h := Power.single_WO _ (sequence d n).pr
  rw [stage,epsilon_succ] at h
  rw [Function.iterate_succ_apply']
  exact h

theorem exact_limit (d : ℕ) :
    woPTO aca₀ (scheme d)=Original.nextLimit (b (d+1)) ∧
    woPTO strongBase (scheme d)=Original.nextLimit (b (d+1)) := by
  let u := Original.nextLimit (b (d+1))
  have h : u ∈ upperBounds (spectrum aca₀ (scheme d)) := by
    apply scheme_bound pa_correct (wo_realized (fun i => (sequence d i).P))
    intro n
    rw [stage,epsilon_succ]
    exact (Function.iterate_succ_apply' epsilonAbove n (b (d+1))) ▸
      (show epsilonAbove^[n+1] (b (d+1)) ≤ u from le_ciSup bddAbove_of_small (n+1))
  have bd : BddAbove (spectrum aca₀ (scheme d)) := ⟨_,h⟩
  have s : spectrum strongBase (scheme d) ⊆ spectrum aca₀ (scheme d) := by
    rintro _ ⟨P,p,rfl⟩
    exact ⟨P,strong_sub p,rfl⟩
  have l : u ≤ woPTO strongBase (scheme d) := by
    apply Ordinal.iSup_le_iff.mpr
    intro n
    let A := sequence d n
    obtain ⟨T,_,t,g⟩ := strong_cofinal (Γ:=scheme d) A.ns
      (show Proven arithmeticTruth (scheme d) A.P from Derives.hyp ⟨n,rfl⟩)
    exact (Order.le_succ _).trans ((stage d n).symm.le.trans
      (g.trans (le_csSup (bd.mono s) ⟨T,t,rfl⟩)))
  have v : woPTO strongBase (scheme d) ≤ woPTO aca₀ (scheme d) :=
    csSup_le' fun _ r => le_csSup bd (s r)
  have a : woPTO aca₀ (scheme d) ≤ u := csSup_le' h
  exact ⟨le_antisymm a (l.trans v),le_antisymm (v.trans a) l⟩
end
#print axioms stage
#print axioms finite_exact
#print axioms exact_limit
end OmegaY.PTO.Gap.Scale
