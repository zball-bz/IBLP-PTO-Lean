import GapNext.InitialPairs

/-! Any external finite chain of increasing old roots can be built one step at a time.
The adjacent predecessor supplies a charge to every later point of the chain. -/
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


variable {q t p x y : Axis H}

theorem Hit.le (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A) (s : NoBound H (k+2))
    (l : q ≤ t) (u : t < a H) (p : t < x) (e : Hit H A k t x) : Hit H A k q x := by
  obtain ⟨W,w,r⟩ := e
  obtain ⟨J,j⟩ := table_for P D h s (l.trans_lt u)
  apply Exists.intro J
  refine ⟨j,(top_agreement j w l).mpr ?_⟩
  have m := (all_old w u (a H) (pay k t) (.inr le_rfl) x).mp r
  refine (all_old w u (a H) (pay k q) (.inr (pay_le l)) x).mpr
    ⟨charge_ok _ _ _,m.2.1,charge_fit (fun _ => l.trans p.le),?_⟩
  intro n d c f v b
  exact m.2.2.2 _ _ c f v (fun i j z e => (b _ _ _ e).trans_le (pay_le l))

structure Stair (H : HeadData V) (A : Raw (Tests V)) (k : ℕ) where
  x : ℕ → Axis H
  first : x 0=γ H
  inc : StrictMono x
  small : ∀ i, x i < a H
  permit : ∀ i n j, i<n → n<j → Linked H A k (x i) (x n) (x j)

theorem stair (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A) (s : NoBound H (k+2))
    (u : Unbounded H A k) : Nonempty (Stair H A k) := by
  let N := HeadClock.O H
  have step (x : N) : ∃ y : N, High H A k x.val y.val := by
    obtain ⟨y,_,v⟩ := u x.val x.property x.val x.property
    exact ⟨⟨y,v.inside⟩,v⟩
  choose f a using step
  let x : ℕ → N := Nat.rec (HeadClock.omega H) (fun _ => f)
  have v (i) : High H A k (x i).val (x (i+1)).val := a _
  have inc : StrictMono (fun i => (x i).val) := strictMono_nat_of_lt_succ fun i => (v i).lt
  refine ⟨fun i => (x i).val,rfl,inc,fun _ => (x _).property,?_⟩
  rintro i (_|n) (_|j) e t
  · omega
  · omega
  · omega
  have a := Nat.le_of_lt_succ e
  have b := Nat.lt_of_succ_lt_succ t
  have u := (v n).hit.le P D h s (inc.monotone a) (x n).property (v n).lt
  exact (v j).join (inc.monotone (a.trans b.le)) (inc t) u

#print axioms Hit.le
#print axioms stair
end GapStudy.GapNext.Spines

