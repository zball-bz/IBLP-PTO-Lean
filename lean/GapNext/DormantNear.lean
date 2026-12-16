import GapNext.DormantCold

/-! When the outstanding debt is the last column, the actual numerical operation has width one. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Dormant
open OneY OneY.Numeric Native
open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s h : ℕ} {β τ : Point (s+1)} {v t : ZeroY.Expr}

structure Near (u x y : ℕ) (D : Scores) : Prop where
  sleep : Sleeping (u+1) D
  star : Star D (u+1) x y
  endAt : u=x+2
namespace Near
variable (Q : Near u x y D)
include Q

theorem bud : Bud (u+1) D x y := Q.sleep.stem Q.star

theorem end_eq : u=y+1 := by have := Q.endAt;have := Q.bud.atOne;omega

theorem no_star {a b : ℕ} (z : Star D (u+1) a b) (l : x≤a) : a=x ∧ b=y := by
  have w := Q.sleep.stem z
  have e := Q.bud
  have := z.last
  have := Q.endAt; have := e.atOne; have := w.atOne
  by_cases s : a=y
  · subst a
    exact False.elim (by have := e.height;have := w.floor;omega)
  omega

theorem paid (sh : Shallow 2 t) (rd : Reads 2 t D) (l : t.values.length = u+1)
    (debt : 0 < D 0 y u) : findBadRoot t.values t.legal u = some ⟨0,0,y⟩ := by
  have a := Q.endAt
  have e := Q.bud
  have m := e.atOne
  have pos := debt
  rw [rd (by decide : 0<2) (by omega) (by omega)] at pos
  have path := (score_iff (level (word t) 0) (show y≠u by omega)).mp pos
  have par : ((level (word t) 0).row 0).parent u = some y := by
    cases path with
    | direct t => exact t
    | @step _ w h l =>
      have := h.lt
      have := ((level (word t) 0).row 0).parent_left l
      omega
  cases f : findBadRoot t.values t.legal u with
  | none =>
    have hm : ((level (word t) 0).row 0).parent u=none := (findBadRoot_none_iff _ _ _).mp f
    rw [hm] at par
    contradiction
  | some z =>
    obtain ⟨k,j,c⟩ := z
    have b : BadAt (word t) k j u c := (findBadRoot_sound _ _ _ f).2
    have hk := sh.bound (by omega) b
    have cl := Blocks.before b
    have pay : Fire D u c k j := by
      refine ⟨cl,hk,?_⟩
      rw [rd hk cl.le (by omega)]
      exact (score_iff (level (word t) k) cl.ne).mpr (.direct b.1)
    have v := Barrier.left e.split (by omega) Q.sleep.valid pay
    have g := pay.fee
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · have h : D 0 c u ≤ 1 := by
        rcases v.lt_or_eq with p|rfl
        · exact (e.short p (by omega) cl (Nat.lt_succ_self _)).1
        exact ((Q.sleep.valid.layer (by decide : 0<2)).bound cl (Nat.lt_succ_self _)).trans_eq e.floor
      obtain rfl : j=0 := by omega
      have w : ((level (word t) 0).row 0).parent u=some c := b.1
      rw [par] at w
      obtain rfl := Option.some.inj w
      rfl
    have := (Q.no_star ⟨cl,Nat.lt_succ_self _,(Nat.succ_pos _).trans_le g⟩ v).2
    omega

theorem ready (z : D 0 y u = 0) : Diagram (u+1) (active x D) := by
  have e {a b} (s : Star (active x D) (u+1) a b) : a=x ∧ b=y := by
    have t := s.hit
    unfold active mask at t
    split at t
    · omega
    next v =>
    exact Q.no_star ⟨s.lt,s.last,t⟩ (le_of_not_gt fun k => v ⟨rfl,decide_eq_true k,s.lt.ne⟩)
  have g := Q.bud
  have m := g.atOne
  have s := Q.endAt
  refine ⟨mask_valid Q.sleep.valid _,?_,?_,?_⟩
  · intro a b r
    obtain ⟨rfl,rfl⟩ := e r
    simp only [active,mask,lt_self_iff_false,decide_false,Bool.false_eq_true,false_and,
      and_false,if_false,g.top]
  · intro a b r
    obtain ⟨rfl,rfl⟩ := e r
    rw [active,low,g.height,g.floor]
  intro a b r i j p t v h l
  obtain ⟨rfl,rfl⟩ := e r
  rw [active,low,show i=b by omega,show j=u by omega,z]

#print axioms paid
end Near
end Dormant
end GapStudy.GapNext.Leaf

