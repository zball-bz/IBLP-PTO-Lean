import GapNext.RootSetup

/-! The initial dynamic threshold is x, not x+1. Every authorized price
is rooted strictly before its paying column. The other band is inert. -/
namespace GapStudy.GapNext.SpineOrder
open OneY.PairPTO OneY.PairPTO.Window.Relax OneY.PairPTO.Window.Relax.Serial
open OneY.PairPTO.Window.Relax.Priority
open Ordinal
variable {d m n j i k x y z t a l s c u : ℕ} {D E F : Scores}


def seed : Scores := fun i x y =>
  if i=0 then (if x=y then x+1 else x) else (if x=y then 1 else 0)

def root (n : ℕ) : Scripts.State := (n,seed)

theorem seed_clean (n : ℕ) : Clean 1 0 n seed := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro _ _ _ _ _ _
    unfold seed;split_ifs <;> omega
  · intro i l
    have h : i=0 := by omega
    subst i
    constructor
    · intro x _;simp [seed]
    · intro a b l _;simp [seed,l.ne]
    intro a b k f g _
    simp [seed,f.ne,g.ne,(f.trans g).ne]
  · intro i j x y h l u _ q
    simp [seed,u.ne,show j≠0 by omega] at q
  · intro x y l _;simp [seed,l.ne]
  intro _ _;simp [seed]

theorem downward {x : ℕ × Scores} (a : Acc (plays false false d) x) :
    ∀ D, Small d x.1 D → Small d x.1 x.2 → Below d x.1 D x.2 →
      Acc (plays false false d) (x.1,D) := by
  induction a with
  | intro x _ ih =>
    intro D l t b
    constructor
    intro y p
    obtain ⟨G,h,z,s,f⟩ := back p l t b
    exact ih (y.1,G) (subplay h) y.2 z s f

theorem acc (n : ℕ) : Acc (step 1) (root n) := by
  rw [←all_free]
  have s := (seed_clean n).good.1
  exact downward (reachable false 1 n) seed s (Neighbour.good 1 n).1 s

noncomputable def rank (n : ℕ) := (acc n).rank

theorem bound (n : ℕ) : rank n ≤ cost 1 n := by
  rw [←Priority.free]
  apply le_trans (shiftRank (all_free 1).symm (acc n)
    (show Acc (plays false false 1) (root n) from (all_free 1).symm ▸ acc n)).le
  exact second _ _ (seed_clean n).good.1 (Neighbour.good 1 n).1 (seed_clean n).good.1

theorem increasing : StrictMono rank := by
  intro m n p
  exact Acc.rank_lt_of_rel (acc n)
    (show step 1 (root m) (root n) from ⟨n,seed,id,.refl,p,rfl⟩)

#print axioms acc
#print axioms bound
#print axioms increasing
end GapStudy.GapNext.SpineOrder

