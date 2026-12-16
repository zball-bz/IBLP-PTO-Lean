import GapNext.FanPlan

/-! An exposed final row may feed a seam because the relocated old payer still carries the original price one row higher. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Fan
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}
noncomputable section
variable {γ : Point (s+1)}
namespace Plan
variable (A : Plan (u+1) D β τ) (H : Charge D u c k j) (f : A.Return c u k j)

theorem hub : β ∈ A.scope u :=
  Finset.mem_union_left _ (Finset.mem_insert_self _ _)

def move (x : ℕ) := if x<u then f.map (A.role x) else A.role (orig c u x)

include H
theorem move_old (f : A.Return c u k j) (x : ℕ) :
    A.move f (old c u x)=A.role x := by
  rw [move,orig_old H.lt]
  rcases lt_or_ge x c with l|l
  · rw [old_of_lt l,if_pos (l.trans H.lt)]
    exact f.fixed (A.in_scope (l.trans H.lt)) (A.inc l (H.lt.trans H.un))
  rw [old_of_ge l,if_neg (by have := H.lt;omega)]

theorem fix_fee (f : A.Return c u k j) (e : γ ∈ A.fees) : f.map γ=γ :=
  f.fixed (Finset.mem_union_left _ e) ((A.in_fees_le e).trans_lt (A.above (H.lt.trans H.un)))

theorem new_high (f : A.Return c u k j)
    (e : Star (D.copy c u k j) (u+(u-c)+1) x y) : Edge β (A.move f x) (A.move f y) := by
  rcases H.high_primary e with ⟨l,w⟩|⟨v,d,rfl,rfl,w⟩
  · rw [move,move,if_pos (e.lt.trans l),if_pos l]
    have s := f.keep A.hub (A.in_scope (e.lt.trans l)) (A.in_scope l) (A.high w)
    rwa [A.fix_fee H f (Finset.mem_insert_self _ _)] at s
  rw [A.move_old H,A.move_old H]
  exact A.high w

theorem old_low (m : x < y) (l : y < u+1) (t : 0 < i)
    (r : i ≤ Score.updated (D 0) c u k 0 x y) :
    Edge (price β (A.b.oldTag c k x i)) (A.role x) (A.role y) :=
  lower (A.b.old_le H m.le l r)
    (A.b.tag_cap (m.trans l) (H.sep.low.bound m l))
    (A.low m l ((H.sep.low.updated_pos (H.lt.trans H.un)).mp (t.trans_le r)) le_rfl)

theorem inner_low (f : A.Return c u k j) (m : x < y) (l : y < u)
    (t : 0 < i) (r : i ≤ D 0 x y) :
    Edge (price β (A.b.tag x i)) (f.map (A.role x)) (f.map (A.role y)) := by
  have v := l.trans H.un
  have z := m.trans v
  have b := r.trans (H.sep.low.bound m v)
  have g := A.in_fees z b
  have s := f.keep (Finset.mem_union_left _ g) (A.in_scope (m.trans l)) (A.in_scope l)
    (A.low m v t r)
  rw [A.fix_fee H f g] at s
  exact s

theorem seam_price (m : c ≤ x) (l : x < u) (r : i ≤ Score.seam (D 0) c u k j 0 x y) :
    price β (A.b.tag x i)<A.charge c k j := by
  rw [A.b.source_tag H m l r,charge]
  split
  · next e =>
    subst k
    have v : i < j+1 := Nat.lt_succ_of_le (r.trans ((min_le_left _ _).trans (min_le_left _ _)))
    exact cheaper (A.b.up (H.lt.trans H.un) v (H.fee.trans (H.sep.low.bound H.lt H.un)))
      (A.b.tag_cap (H.lt.trans H.un) (H.fee.trans (H.sep.low.bound H.lt H.un)))
  exact cheap (A.b.tag_cap (H.lt.trans H.un) (Account.seam H m l r).1)

theorem seam_low (f : A.Return c u k j) (m : c ≤ x) (l : x < u) (a : c ≤ y) (z : y < u+1)
    (t : 0 < i) (r : i ≤ Score.seam (D 0) c u k j 0 x y) :
    Edge (price β (A.b.tag x i)) (f.map (A.role x)) (A.role y) := by
  have e := r.trans ((min_le_left _ _).trans (min_le_right _ _))
  have b := e.trans (H.sep.low.bound l H.un)
  have g := A.in_fees (l.trans H.un) b
  have s := f.endAt (Finset.mem_union_left _ g) (A.in_scope l)
    (A.seam_price H m l r) (A.low l H.un t e)
  rw [A.fix_fee H f g] at s
  rcases a.lt_or_eq with a|rfl
  · exact Dynamic.chain s (by rw [A.b.source_tag H m l r]
                              exact A.low a z t (Account.seam H m l r).2.2.1)
  exact s

#print axioms seam_low

end Plan
end
end Fan
end GapStudy.GapNext.Leaf

