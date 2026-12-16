import GapNext.TwinPlan

/-! Reflection across the selected endpoint preserves all active prices. Actual terminal preparations may repeat any finite number of times. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

variable {G : Book}
noncomputable section
variable {γ : Point (s+1)}
namespace Plan
variable (A : Plan G (u+1) D β τ) (H : Billing G D u c k j) (f : A.Return c u k j)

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
    (A.b.tag_cap (m.trans l) (H.d.low.bound m l))
    (A.low m l ((H.d.low.updated_pos (H.lt.trans H.un)).mp (t.trans_le r)) le_rfl)

theorem inner_low (f : A.Return c u k j) (m : x < y) (l : y < u)
    (t : 0 < i) (r : i ≤ D 0 x y) :
    Edge (price β (A.b.tag x i)) (f.map (A.role x)) (f.map (A.role y)) := by
  have v := l.trans H.un
  have z := m.trans v
  have b := r.trans (H.d.low.bound m v)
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
    exact cheaper (A.b.up (H.lt.trans H.un) v (H.fee.trans (H.d.low.bound H.lt H.un)))
      (A.b.tag_cap (H.lt.trans H.un) (H.fee.trans (H.d.low.bound H.lt H.un)))
  exact cheap (A.b.tag_cap (H.lt.trans H.un) (Account.seam H m l r).1)

theorem seam_low (f : A.Return c u k j) (m : c ≤ x) (l : x < u) (a : c ≤ y) (z : y < u+1)
    (t : 0 < i) (r : i ≤ Score.seam (D 0) c u k j 0 x y) :
    Edge (price β (A.b.tag x i)) (f.map (A.role x)) (A.role y) := by
  have e := r.trans ((min_le_left _ _).trans (min_le_right _ _))
  have b := e.trans (H.d.low.bound l H.un)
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
noncomputable section
variable {γ : Point (s+1)}
namespace Plan
variable (A : Plan G (u+1) D β τ) (H : Billing G D u c k j) (f : A.Return c u k j)

include H
theorem new_low (f : A.Return c u k j) (l : x < y) (q : y < u+(u-c)+1)
    (t : 0 < i) (r : i ≤ D.copy c u k j 0 x y) :
    Edge (price β ((A.b.update H).tag x i)) (A.move f x) (A.move f y) := by
  change Edge (price β (A.b.nextTag c k x i)) _ _
  unfold Scores.copy at r
  rw [show u+(u-c)+1=u+1+(u-c) by omega] at q
  rcases Neighbour.rect l.le H.lt H.un q with e|⟨v,w,rfl,rfl,b,z⟩|⟨w,rfl,b,m,d,a⟩
  · rw [Score.copy_internal e] at r
    rw [Account.nextTag,if_pos (l.trans e),move,move,if_pos (l.trans e),if_pos e]
    exact A.inner_low H f l e t r
  · rw [Score.copy_old H.lt b] at r
    rw [A.move_old H,A.move_old H,A.b.tag_old H]
    exact A.old_low H ((monotone c u).lt_iff_lt.mp l) z t r
  rw [Score.copy_cross H.lt b m d] at r
  rw [A.move_old H,move,if_pos m,Account.nextTag,if_pos m]
  exact A.seam_low H f b m d a t r

theorem new_inc (f : A.Return c u k j) (l : x < y) (q : y < u+(u-c)+1) :
    A.move f x < A.move f y := by
  rw [show u+(u-c)+1=u+1+(u-c) by omega] at q
  rcases Neighbour.rect l.le H.lt H.un q with e|⟨v,w,rfl,rfl,b,z⟩|⟨w,rfl,b,m,d,a⟩
  · rw [move,move,if_pos (l.trans e),if_pos e]
    exact f.inc (A.in_scope (l.trans e)) (A.in_scope e) (A.inc l (e.trans H.un))
  · rw [A.move_old H,A.move_old H]
    exact A.inc ((monotone c u).lt_iff_lt.mp l) z
  rw [A.move_old H,move,if_pos m]
  rcases d.lt_or_eq with d|rfl
  · exact (f.below (A.in_scope m)).trans (A.inc d a)
  exact f.below (A.in_scope m)

def update (f : A.Return c u k j) : Plan G (u+(u-c)+1) (D.copy c u k j) β τ where
  b := A.b.update H
  role := A.move f
  above := by
    intro i l
    rcases Account.cases H l with e|⟨x,rfl,v⟩
    · rw [move,if_pos e]
      have z := f.inc A.hub (A.in_scope e) (A.above (e.trans H.un))
      rwa [A.fix_fee H f (Finset.mem_insert_self _ _)] at z
    rw [A.move_old H]
    exact A.above v
  below := by
    intro i l
    rcases Account.cases H l with e|⟨x,rfl,v⟩
    · rw [move,if_pos e]
      exact (f.below (A.in_scope e)).trans (A.below (H.lt.trans H.un))
    rw [A.move_old H]
    exact A.below v
  inc := A.new_inc H f
  low := A.new_low H f
  high := A.new_high H f


#print axioms update
end Plan
end

end Twin
end GapStudy.GapNext.Leaf
