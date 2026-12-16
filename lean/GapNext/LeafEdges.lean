import GapNext.LeafPrice

/-! Transport of high and low charges. On a seam the reflected cheap edge lands on the original hub. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s : ℕ} {β γ τ : Point (s+1)}
noncomputable section

namespace Mark
variable (A : Mark n D β τ) (h : Pay D n c u k j) (f : A.Return c u k j)

theorem hub : β ∈ A.scope u :=
  Finset.mem_union_left _ (Finset.mem_insert_self _ _)

def move (x : ℕ) := if x<u then f.map (A.role x) else A.role (orig c u x)

include h
theorem move_old (f : A.Return c u k j) (x : ℕ) :
    A.move f (old c u x)=A.role x := by
  rw [move,orig_old h.cu]
  rcases lt_or_ge x c with l|l
  · rw [old_of_lt l,if_pos (l.trans h.cu)]
    exact f.fixed (A.in_scope (l.trans h.cu)) (A.inc l (h.cu.trans h.un))
  rw [old_of_ge l,if_neg (by have := h.cu;omega)]

theorem fix_fee (f : A.Return c u k j) (e : γ ∈ A.fees) : f.map γ=γ :=
  f.fixed (Finset.mem_union_left _ e) ((A.in_fees_le e).trans_lt (A.above (h.cu.trans h.un)))

theorem new_high (f : A.Return c u k j)
    (e : Star (D.copy c u k j) (fresh n c u) x y) : Edge β (A.move f x) (A.move f y) := by
  rcases h.high_primary e with ⟨l,w⟩|⟨v,d,rfl,rfl,w⟩
  · rw [move,move,if_pos (e.lt.trans l),if_pos l]
    have s := f.keep A.hub (A.in_scope (e.lt.trans l)) (A.in_scope l) (A.high w)
    rwa [A.fix_fee h f (Finset.mem_insert_self _ _)] at s
  rw [A.move_old h,A.move_old h]
  exact A.high w

theorem old_low (m : x < y) (l : y < n) (t : 0 < i)
    (r : i ≤ Score.updated (D 0) c u k 0 x y) :
    Edge (price β (A.b.oldTag c u k x i)) (A.role x) (A.role y) :=
  lower (A.b.old_le h m.le l r)
    (A.b.tag_cap (m.trans l) (h.d.low.bound m l))
    (A.low m l ((h.d.low.updated_pos (h.cu.trans h.un)).mp (t.trans_le r)) le_rfl)

theorem inner_low (f : A.Return c u k j) (m : x < y) (l : y < u)
    (t : 0 < i) (r : i ≤ D 0 x y) :
    Edge (price β (A.b.cutTag c u k x i)) (f.map (A.role x)) (f.map (A.role y)) := by
  have v := l.trans h.un
  have z := m.trans v
  have b := r.trans (h.d.low.bound m v)
  have g := A.in_fees z b
  have s := f.keep (Finset.mem_union_left _ g) (A.in_scope (m.trans l)) (A.in_scope l)
    (A.low m v t r)
  rw [A.fix_fee h f g] at s
  exact lower (A.b.cut_le h z _) (A.b.tag_cap z b) s

theorem seam_price (m : c ≤ x) (l : x < u) (r : i ≤ Score.seam (D 0) c u k j 0 x y) :
    price β (A.b.tag x i)<A.charge c k j := by
  rw [←A.b.share m (l.trans h.un) (Bank.seam_at h m l r).1,charge]
  split
  · next e =>
    subst k
    have v : i < j+1 := Nat.lt_succ_of_le (r.trans ((min_le_left _ _).trans (min_le_left _ _)))
    exact cheaper (A.b.up (h.cu.trans h.un) v (h.fee.trans (h.d.low.bound h.cu h.un)))
      (A.b.tag_cap (h.cu.trans h.un) (h.fee.trans (h.d.low.bound h.cu h.un)))
  exact cheap (A.b.tag_cap (h.cu.trans h.un) (Bank.seam_at h m l r).2)

theorem seam_low (f : A.Return c u k j) (m : c ≤ x) (l : x < u) (a : c ≤ y) (z : y < n)
    (t : 0 < i) (r : i ≤ Score.seam (D 0) c u k j 0 x y) :
    Edge (price β (A.b.cutTag c u k x i)) (f.map (A.role x)) (A.role y) := by
  have e := r.trans ((min_le_left _ _).trans (min_le_right _ _))
  have b := e.trans (h.d.low.bound l h.un)
  have g := A.in_fees (l.trans h.un) b
  have s := f.endAt (Finset.mem_union_left _ g) (A.in_scope l)
    (A.seam_price h m l r) (A.low l h.un t e)
  rw [A.fix_fee h f g] at s
  have v := lower (A.b.cut_le h (l.trans h.un) _) (A.b.tag_cap (l.trans h.un) b) s
  rcases a.lt_or_eq with a|rfl
  · exact Dynamic.chain v (by rw [A.b.seam_share h m l r]
                              exact A.old_low h a z t (r.trans (min_le_right _ _)))
  exact v

#print axioms seam_low
end Mark
end
end GapStudy.GapNext.Leaf

