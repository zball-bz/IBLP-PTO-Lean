import GapNext.DynamicSource

/-! Shift all active roles and prices by one. Positive links to an extra
last marker let any backward move count as a genuine round.
The argument follows OneYTruth/BareGap/Flag and its upstream dependencies in
Phyrion1343/WO-PTO-Lean b4dc246 (Apache-2.0, see ../LICENSE-WO-PTO-Lean),
with the strict initial charge convention used throughout this development. -/
namespace GapStudy.GapNext.Dynamic
open OneY.PairPTO OneY.PairPTO.Window.Relax
open OneY.PairPTO.Source (Request schedule fair Stage)
open Ordinal
variable {r m n i j k c u p q a t l : ℕ}


open Price (old old_of_lt old_of_ge old_cut)
variable {M D : Scores}

def Shield (n : ℕ) (M D : Scores) :=
  ∀ x y, x ≤ y → y < n → M 0 x y + 1 ≤ D 0 (x+1) (y+1)

theorem old_shift (x c u : ℕ) : old (c+1) (u+1) (x+1)=old c u x + 1 := by
  unfold old
  split_ifs <;> omega

theorem push {x y : ℕ} (d : x+1 ≤ y) :
    Price.liftPrice c u x + 1 ≤ Price.liftPrice (c+1) (u+1) y := by
  unfold Price.liftPrice
  split_ifs <;> omega

theorem Shield.copy (h : Shield n M D) (l : c < u) (m : u < n) :
    Shield (n+(u-c)) (Prices.copy M c u 0 p) (update 1 D (c+1) (u+1) 0 (p+1)) := by
  intro x y a b
  change Price.copy (M 0) c u p x y + 1 ≤
    Price.copy (D 0) (c+1) (u+1) (p+1) (x+1) (y+1)
  simp only [Price.copy, Nat.add_lt_add_iff_right,show u+1-(c+1)=u-c by omega]
  split
  · exact h _ _ a (by omega)
  have e : y+1-(u-c) = y-(u-c)+1 := by omega
  rw [e]
  split
  · exact h _ _ (by omega) (by omega)
  split
  · unfold Price.seam
    have q := h x u (by omega) m
    have w := push (c:=c) (u:=u) (h c (y-(u-c)) (by omega) (by omega))
    omega
  rw [show x+1-(u-c)=x-(u-c)+1 by omega]
  exact push (h _ _ (by omega) (by omega))

structure Flag (x : Point r) (t : ℕ) (D : Scores) : Prop where
  born : x.Alive t
  shield : Shield (stage r t).width (stage r t).M D
  link : 0 < D 0 ((stage r t).pos x.name+1) ((stage r t).width+1)

theorem now (x : Point r) (h : x.Alive 0) : Flag x 0 SpineOrder.seed := by
  refine ⟨h,?_,?_⟩
  · intro i j l m
    change SpineOrder.seed 0 i j + 1 ≤ SpineOrder.seed 0 (i+1) (j+1)
    simp [SpineOrder.seed]
    split <;> omega
  simp [SpineOrder.seed]
  split <;> omega

theorem link_copy {x : ℕ} (m : u < n) (b : 0 < D 0 (x+1) (n+1)) :
    0 < update 1 D (c+1) (u+1) 0 (p+1) 0 (old c u x+1) (n+(u-c)+1) := by
  change 0 < Price.copy (D 0) (c+1) (u+1) (p+1) (old c u x+1) (n+(u-c)+1)
  unfold Price.copy Price.seam Price.liftPrice old
  simp only [show u+1-(c+1)=u-c by omega]
  rw [show n+(u-c)+1-(u-c)=n+1 by omega]
  split_ifs <;> first | omega | (rw [show x+(u-c)+1-(u-c)=x+1 by omega]; omega)

#print axioms Shield.copy
#print axioms link_copy
end GapStudy.GapNext.Dynamic

