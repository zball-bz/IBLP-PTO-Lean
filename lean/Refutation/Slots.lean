import Refutation.Eval
import Refutation.Shape

/-! The allocation of slots is exactly that of ThreeSort.Sorts and
ThreeSort.Compile. Each quantifier admits all future assignments. -/
namespace GapStudy.Refutation.Worlds
open Function ThreeSort Tagged
variable {S : Site} {M : Worlds S} {w v : S.W}
  {s : Slots} {σ : ℕ → M.Val w} {a : M.Args w} {m d j : ℕ}

def Match (M : Worlds S) (s : Slots) (σ : ℕ → M.Val w) (a : M.Args w) (m : ℕ) :=
  ∀ i, i < m → σ (s.n i) = .n (a.n i) ∧ σ (s.r i) = .r (a.r i) ∧ σ (s.f i) = .c (a.c i)

theorem Match.keep (e : M.Match s σ a m) (f : S.Hom w v) :
    M.Match s (M.union.push f σ) (M.move f a) m := by
  intro i b
  obtain ⟨x,y,z⟩ := e i b
  simp only [Fibre.push_apply,x,y,z,send,move_n,move_r,move_c,and_self]

theorem Match.weaken (e : M.Match s σ a m) (h : j ≤ m) : M.Match s σ a j :=
  fun i b => e i (Nat.lt_of_lt_of_le b h)

theorem Match.change (e : M.Match s σ a m) (h : s.fresh d) (q : j < d+2) (x : M.Val w) :
    M.Match s (update σ j x) a m := by
  intro i b
  have := h i
  simp only [update_of_ne (by omega : s.n i ≠ j), update_of_ne (by omega : s.r i ≠ j),
    update_of_ne (by omega : s.f i ≠ j)]
  exact e i b

theorem Match.upN {x : M.N.D w} (e : M.Match s σ a m) (t : σ j = .n x) :
    M.Match (s.push .num j) σ (a.number x) m := by
  rintro (_|i) b
  · exact ⟨t,(e 0 b).2⟩
  exact ⟨(e i (by omega)).1,(e (i+1) b).2⟩

theorem Match.upR {x : M.R.D w} (e : M.Match s σ a m) (t : σ j = .r x) :
    M.Match (s.push .real j) σ (a.real x) m := by
  rintro (_|i) b
  · exact ⟨(e 0 b).1,t,(e 0 b).2.2⟩
  exact ⟨(e (i+1) b).1,(e i (by omega)).2.1,(e (i+1) b).2.2⟩

theorem Match.upF {x : M.F.D w} (e : M.Match s σ a m) (t : σ j = .c x) :
    M.Match (s.top j) σ (a.fam x) m := by
  rintro (_|i) b
  · exact ⟨(e 0 b).1,(e 0 b).2.1,t⟩
  exact ⟨(e (i+1) b).1,(e (i+1) b).2.1,(e i (by omega)).2.2⟩

theorem force_low (p : Low) (z : s.fresh (lowDepth p)) (e : M.Match s σ a (lowWidth p)) :
    M.lang.force σ (lowCode p s) ↔ M.low M.upper a p := by
  induction p generalizing w s σ a with
  | eq i j | rel _ i j =>
    rw [lowCode,Language.force,low,(e i (by rw [lowWidth];omega)).1,(e j (by rw [lowWidth];omega)).1]
    try rw [Nat.add_comm 5]
    rfl
  | mem i j =>
    rw [lowCode,Language.force,low,(e i (by rw [lowWidth];omega)).1,(e j (by rw [lowWidth];omega)).2.1]
    rfl
  | elem i j =>
    rw [lowCode,Language.force,low,(e i (by rw [lowWidth];omega)).2.1,(e j (by rw [lowWidth];omega)).2.2]
    rfl
  | neg p ih =>
    rw [lowCode,Language.force,low]
    exact forall_congr' fun _ => forall_congr' fun f => not_congr (ih z (e.keep f))
  | and p q ih jh =>
    rw [lowDepth] at z
    rw [lowWidth] at e
    exact and_congr (ih (z.weaken (Nat.le_max_left _ _)) (e.weaken (Nat.le_max_left _ _)))
      (jh (z.weaken (Nat.le_max_right _ _)) (e.weaken (Nat.le_max_right _ _)))
  | all k p ih =>
    rw [lowDepth] at z
    rw [lowWidth] at e
    cases k
    · rw [lowCode,KindIndex,M.sortedN,low]
      refine forall_congr' fun v => forall_congr' fun f => forall_congr' fun x => ih (z.push _) ?_
      exact ((e.keep f).change z (Nat.lt_succ_self (lowDepth p+2)) (.n x)).upN (update_self _ _ _)
    rw [lowCode,KindIndex,M.sortedR,low]
    refine forall_congr' fun v => forall_congr' fun f => forall_congr' fun x => ih (z.push _) ?_
    exact ((e.keep f).change z (Nat.lt_succ_self (lowDepth p+2)) (.r x)).upR (update_self _ _ _)

theorem force_code (p : Full) (z : s.fresh (depth p)) (e : M.Match s σ a (width p)) :
    M.lang.force σ (code p s) ↔ M.full a p := by
  induction p generalizing w s σ a with
  | low p => exact force_low p z e
  | neg p ih =>
    rw [code,Language.force,full]
    exact forall_congr' fun _ => forall_congr' fun f => not_congr (ih z (e.keep f))
  | and p q ih jh =>
    rw [depth] at z
    rw [width] at e
    exact and_congr (ih (z.weaken (Nat.le_max_left _ _)) (e.weaken (Nat.le_max_left _ _)))
      (jh (z.weaken (Nat.le_max_right _ _)) (e.weaken (Nat.le_max_right _ _)))
  | all k p ih =>
    rw [depth] at z
    rw [width] at e
    cases k
    · rw [code,KindIndex,M.sortedN,full]
      refine forall_congr' fun v => forall_congr' fun f => forall_congr' fun x => ih (z.push _) ?_
      exact ((e.keep f).change z (Nat.lt_succ_self (depth p+2)) (.n x)).upN (update_self _ _ _)
    rw [code,KindIndex,M.sortedR,full]
    refine forall_congr' fun v => forall_congr' fun f => forall_congr' fun x => ih (z.push _) ?_
    exact ((e.keep f).change z (Nat.lt_succ_self (depth p+2)) (.r x)).upR (update_self _ _ _)
  | allF p ih =>
    rw [depth] at z
    rw [width] at e
    rw [code,M.sortedF,full]
    refine forall_congr' fun v => forall_congr' fun f => forall_congr' fun x => ih z.top ?_
    exact ((e.keep f).change z (Nat.lt_succ_self (depth p+2)) (.c x)).upF (update_self _ _ _)

#print axioms force_code
end GapStudy.Refutation.Worlds
