import GapBridge.ParamPlan

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneCalcChart.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Param
open OneY.PairPTO OneY.PairPTO.ACA PairClause Transfer PlanLanguage Geo Raw Function
variable {N : Type} {W : ℕ → N → N → Prop} {P : N → Prop}

noncomputable section
open OmegaY.PTO.Gap.GOneCalc (Mode slice slice_truth slot0 slot1 slot2 slot3 slot4 slot5 slot6 base_exists)
open OmegaY.PTO.Sentence (num graph_const num_nat)
def slot7 := slot0 + 7
def slot8 := slot0 + 8

def spec (K a b e L i : ℕ) : Mode :=
  if i < slot0 then .direct i
  else match i - slot0 with
    | 0 => .indexed a
    | 1 => .indexed b
    | 2 => .direct succIndex
    | 3 => .direct lookupIndex
    | 4 => .indexed e
    | 5 => .indexed L
    | 6 => .direct (runIndex (.const K))
    | 7 => .indexed (runIndex (.comp .succ .left))
    | _ => .direct zeroIndex

def slots : ℕ → ℕ
  | 0 => slot0
  | 1 => slot1
  | 2 => slot2
  | 3 => slot3
  | 4 => slot6
  | 5 => slot7
  | _ => slot8

variable (K a b e L : ℕ) (R : Raw W) (r : N)

set_option maxHeartbeats 400000

theorem at_left : slice (spec K a b e L) R r leftIndex = W leftIndex := by
  have l : leftIndex < slot0 := base_exists.choose_spec.1
  simp [slice,spec,l,Mode.interp]
theorem at_right : slice (spec K a b e L) R r rightIndex = W rightIndex := by
  have l : rightIndex < slot0 := base_exists.choose_spec.2.1
  simp [slice,spec,l,Mode.interp]
theorem at_less : slice (spec K a b e L) R r lessIndex = W lessIndex := by
  have l : lessIndex < slot0 := base_exists.choose_spec.2.2
  simp [slice,spec,l,Mode.interp]
theorem at_edge : slice (spec K a b e L) R r slot4 = fun x y => W e (R.pair r x) y := by
  simp [slice,spec,slot4,Mode.interp]
theorem at_order : slice (spec K a b e L) R r slot5 = fun x y => W L (R.pair r x) y := by
  simp [slice,spec,slot5,Mode.interp]
private def ops (K : ℕ) (wa po : N → N) : ℕ → N → N
  | 0 => fun x => wa (R.pair r x)
  | 1 => fun x => po (R.pair r x)
  | 2 => R.S
  | 3 => R.lookup
  | 4 => fun _ => num R K
  | 5 => fun _ => R.S r
  | _ => fun _ => R.zero

variable {a b}

def chart {wa po : N → N} (w : W a = fun x y => wa x = y)
    (p : W b = fun x y => po x = y)
    (l : W leftIndex = fun x y => R.left x = y) (t : W rightIndex = fun x y => R.right x = y) :
    Chart (slice (spec K a b e L) R r) slots where
  G := ⟨R.pair,R.left,R.right,R.left_pair,R.right_pair,R.pair_unpair,
    (at_left _ _ _ _ _ _ _).trans l,(at_right _ _ _ _ _ _ _).trans t⟩
  op := ops R r K wa po
  graph i := by
    have su : W succIndex = fun x y => R.S x = y :=
      funext fun x => funext fun y => propext ((R.succ_graph x y).trans eq_comm)
    have lo : W lookupIndex = fun x y => R.lookup x = y :=
      funext fun x => funext fun y => propext ((R.lookup_graph x y).trans eq_comm)
    match i with
    | 0 => simp [slice,spec,slots,Mode.interp,w,ops]
    | 1 => simp [slice,spec,slots,slot1,Mode.interp,p,ops]
    | 2 => simp [slice,spec,slots,slot2,Mode.interp,su,ops]
    | 3 => simp [slice,spec,slots,slot3,Mode.interp,lo,ops]
    | 4 => simp [slice,spec,slots,slot6,Mode.interp,graph_const R K,ops]
    | 5 =>
      simp only [slice,spec,slots,slot7,Nat.not_lt_of_le (Nat.le_add_right _ _),if_false,
        Nat.add_sub_cancel_left,Mode.interp,ops]
      funext x y
      exact propext (by rw [R.graph,R.comp_eq];simp [R.left_eq,R.succ_eq,R.left_pair,eq_comm])
    | _ + 6 =>
      have z : W zeroIndex = fun _ y => R.zero = y :=
        funext fun x => funext fun y => propext ((R.zero_graph x y).trans eq_comm)
      simp [slice,spec,slots,slot8,Mode.interp,z,ops]

theorem chart_plan {wa po : N → N} (w : W a = fun x y => wa x = y)
    (p : W b = fun x y => po x = y)
    (l : W leftIndex = fun x y => R.left x = y) (t : W rightIndex = fun x y => R.right x = y) :
    (chart K e L R r w p l t).plan slot4 =
      (⟨fun i => wa (R.pair r i),fun i j => po (R.pair r (R.pair i j)),
         fun i k m x y => slice (spec K a b e L) R r slot4 i
           (R.pair k (R.pair m (R.pair x y)))⟩ : Plan N) := by
  simp only [Chart.plan,chart,ops]

theorem nat_plan (r : ℕ) (w : standard a = fun x y => width K x = y)
    (p : standard b = fun x y => position K x = y) (f : standard e = stageEdge K) :
    (chart K e L standardModel r w p standard_left standard_right).plan slot4 = Sentence.Local.stages K r := by
  have wid : (fun i => width K (Nat.pair r i)) = (Sentence.Local.stages K r).width := by
    funext i
    simp [width]
  have po : (fun i j => position K (Nat.pair r (Nat.pair i j))) = (Sentence.Local.stages K r).pos := by
    funext i j
    simp [position]
  have ed : (fun i k l x y => slice (spec K a b e L) standardModel r slot4 i
       (Nat.pair k (Nat.pair l (Nat.pair x y)))) = (Sentence.Local.stages K r).edge := by
    funext i k l x y
    rw [at_edge,f]
    change stageEdge K (Nat.pair r i) _ = _
    simp [stageEdge]
  refine (chart_plan K e L standardModel r w p standard_left standard_right).trans ?_
  rw [show standardModel.pair = Nat.pair from rfl,wid,po,ed]

theorem nat_valid (w : standard a = fun x y => width K x = y)
    (p : standard b = fun x y => position K x = y) (f : standard e = stageEdge K)
    (code : ∀ r x y, standard L (Nat.pair r x) y ↔ Fair.Lt K r x y) :
    ∀ r ρ, (Sentence.Local.Syntax.laws slots slot4 slot5).Real
      (slice (spec K a b e L) standardModel r) (fun _ => False) ρ := by
  intro r ρ
  let I := chart K e L standardModel r w p standard_left standard_right
  rw [Sentence.Local.Syntax.real_laws I ((at_less K a b e L standardModel r).trans standard_less)
    (fun _ => rfl) (fun _ => num_nat K) (r:=r+1) (fun _ => rfl) slot4 slot5 Nat.zero_le ρ]
  have order : slice (spec K a b e L) standardModel r slot5 = Fair.Lt K r := by
    rw [at_order]
    exact funext fun x => funext fun y => propext (code _ _ _)
  rw [show I.plan slot4 = Sentence.Local.stages K r from nat_plan K e L r w p f,order]
  exact Sentence.Local.canonical K r
end
#print axioms nat_valid
end OmegaY.PTO.Gap.Param
