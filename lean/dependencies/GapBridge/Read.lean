import GapBridge.ReadReflect

/-!
# The parameterized table sentence in the reduct of the original theory

The old segment and definability steps adapt OneYTruth/Gap/GOneRead.lean
in Phyrion1343/WO-PTO-Lean, revision e198ad45ffc3c8cc697eee354471cd58da20998b,
Apache-2.0. The order is used above the reserved positions only.
-/
namespace OmegaY.PTO.Gap.Thin.ParamRead
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode Enumeration BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open ParameterRows (Edges Prices Restricted Allowed)
open GOneRead (L lcode point labels labels_inj number_point def_L projections decode_l
  shift wide pad pad_point pad_mono pad_bound pad_start pad_shift to_code down_equation strict lower drop_code)
variable {k : ℕ} {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {H : HeadData V} {A : Raw (Tests V)} {T : Fin 1 → U}
  {R : Edges H k} {E : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic E} {N : Num V}
noncomputable section

theorem witness (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (hc : Graph.HC (part V))
    (rep : RowMatrix.Represents H A T R) (rows : Restricted H N A R)
    (start : ∃ u b, γ H < u ∧ u < b ∧ b < a H ∧
      ∀ p, Allowed N p → PTO.Fits (ofLex p).2 u → R p u b) :
    Param.Witness A (Reals V) (k+1) N := by
  letI := numOrder H
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨u,b,gu,ub,hb,seed⟩ := start
  obtain ⟨g,e,list⟩ := Enumeration.head_bijection H hc (gu.trans ub) hb
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let P := PairGraph.binary H F A law plus times
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  obtain ⟨l,d⟩ := codes h P D hb list rep N
  refine ⟨_,l,_,d,⟨?_,?_,?_,?_,reflect F h law mix rep rows hb list⟩,
    GOneRead.induction A hb list⟩
  · intro x l
    exact (lt_irrefl _ ((decode_l A e _ _).mp l).2)
  · intro x y z xy yz
    exact (decode_l A e x z).mpr (GOneRead.trans e x y z
      ((decode_l A e _ _).mp xy) ((decode_l A e _ _).mp yz))
  · obtain ⟨x,hx⟩ := e.surjective ⟨u,ub.le⟩
    obtain ⟨y,hy⟩ := e.surjective ⟨b,show b ≤ b from le_rfl⟩
    obtain ⟨p,hp⟩ := h.constants (k+1) A.zero
    have high : (readTable h R N e).High p := fun i l => (hp i l).symm
    refine ⟨x,y,(decode_l A e _ _).mpr ?_,p,high,?_⟩
    · unfold L
      rw [hx,hy]
      exact ⟨gu,ub⟩
    intro i li
    have low : i ≤ N := (h.lt_succ _ _).mp ((h.agree _ _).mp li)
    have gh : γ H < (e x).val := by rw [hx];exact gu
    have fit := high_fits h i gh high
    apply (decode_a h R N e _ _ _ _).mpr
    refine ⟨low,gh,?_⟩
    rw [hx] at fit
    rw [hx,hy]
    exact seed _ low fit
  · intro i p q x y fit lt ax
    exact (decode_a h R N e _ _ _ _).mpr (weaken h hb rows fit lt
      ((decode_a h R N e _ _ _ _).mp ax))

end
#print axioms witness
end OmegaY.PTO.Gap.Thin.ParamRead

namespace OmegaY.PTO.Gap.Original
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct

theorem uniform_tables (k : ℕ) :
    Derives outer (Defined.axioms true k) (tr (Param.statement (k+1))) := by
  apply Defined.proof_iff.mpr
  intro U _ V M g
  obtain ⟨A,h,law,mix,_⟩ := g.arithmetic
  intro ρ η _
  apply (Param.real_statement A (k+1)).mpr
  intro n
  obtain ⟨T,R,p,r,s⟩ := ParameterRows.tables M g h law mix n
  exact ParamRead.witness g.frame h law mix M.hc p r s

#print axioms uniform_tables
end OmegaY.PTO.Gap.Original
