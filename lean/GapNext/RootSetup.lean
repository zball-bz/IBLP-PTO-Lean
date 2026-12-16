import GapNext.Staircase

/-! A single finite protected chain occurs in a genuine endpoint ledger on the
original model's number sort. The arithmetic enumeration depends on the requested width. -/
namespace GapStudy.GapNext.Spines
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Bare.Endpoint Bare.Endpoint.OpenBand
open Function Formula InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}


structure ReadyAt (H : HeadData V) (A : Raw (Tests V)) (k n : ℕ) where
  W : Enough H A k
  x : ℕ → Axis H
  inc : StrictMono x
  upper : ∀ i < n, x i < W.p
  atom : ∀ i j l, i < j → j < l → l < n → W.rel (pay k (x i)) (x j) (x l)

theorem prepare (M : Ground V) (s : NoBound M.toHeadData (k+2))
    (F : Frame V (fun _ => True)) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed M.toHeadData A) (n : ℕ) :
    Nonempty (ReadyAt M.toHeadData A k n) := by
  let H := M.toHeadData
  letI := numOrder H
  letI : Nonempty U := ⟨H.omega⟩
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ:=σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ:=σ) w x y u⟩
  let P := PairGraph.binary H F A law plus times
  obtain ⟨R,rows,search,_,e⟩ := read_to P D h s (γ H) (gamma_lt H)
  obtain ⟨T⟩ := stair P D h s (unlimited M s F h law mix)
  let W : Enough H A k := {
    rel := R, rows := rows, read := search
    p := T.x (n+1), E := T.x (n+2)
    lo := T.first ▸ T.inc (Nat.succ_pos n)
    mid := T.inc (Nat.lt_succ_self _), hi := T.small _
    init := (e _ _ _ (T.small _)).mpr
      (by
        change Linked H A k (γ H) _ _
        rw [← T.first]
        exact T.permit 0 _ _ (Nat.succ_pos n) (Nat.lt_succ_self _))
    coded := Bits.code F h law mix P search }
  exact ⟨W,T.x,T.inc,fun _ m => T.inc (m.trans (Nat.lt_succ_self _)),
    fun i j l w z _ => (e _ _ _ (T.small l)).mpr (T.permit i j l w z)⟩

open OneY.PairPTO.ACA.Geo.Mixed
open Enumeration

structure Steps {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N}
    (W : Ledger M 1 2) (n : ℕ) where
  f : Fin (n+1) → N
  inc : ∀ i j, i < j → W.L (f i) (f j)
  atom : ∀ i j l, i < j → j < l → W.R 0 (f i) (f j) (f l)

theorem permit {n : ℕ} (a : ReadyAt H A 0 (n+1)) (C : Arithmetic H A)
    (e : Num V ≃ Set.Iic a.W.E) {g : Old V} (list : Lists H g.val e) :
    letI := numOrder H
    letI : Zero (Num V) := ⟨A.zero⟩
    Nonempty (Steps (a.W.ledger C e list) n) := by
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  let f (i : Fin (n+1)) := e.symm ⟨a.x i.val,((a.upper _ i.isLt).trans a.W.mid).le⟩
  have pick (i) : (e (f i)).val = a.x i.val := by simp [f]
  constructor
  refine ⟨f,?_,?_⟩
  · intro i j l
    change (e (f i)).val < (e (f j)).val
    rw [pick,pick]
    exact a.inc l
  intro i j l m t
  change a.W.rel (pay 0 (e (f i)).val) (e (f j)).val (e (f l)).val
  rw [pick,pick,pick]
  exact a.atom _ _ _ m t l.isLt

#print axioms prepare
#print axioms permit
end GapStudy.GapNext.Spines

