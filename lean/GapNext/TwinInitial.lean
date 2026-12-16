import GapNext.TwinTransfer

/-! Every finite account whose descendant ranks are below a fixed ordinal fits into an explicit interval of prices. -/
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

noncomputable section
namespace Book
variable (G : Book)

def scale := ω ^ (G.limit+1)
def spacing := ω ^ G.scale
def budget := ω ^ (G.scale+1)

theorem total_lt (f : G.fits n D) (a t m : ℕ) :
    total (G.coin n D a t) m<G.scale := by
  have e : 0<G.limit+1 := bot_lt_of_lt (lt_add_of_pos_right _ one_pos)
  induction m with
  | zero => exact one_lt_opow.mpr ⟨one_lt_omega0,e.ne'⟩
  | succ m ih =>
    rw [total_succ]
    apply isPrincipal_add_omega0_opow (G.limit+1) ih
    by_cases h : Pair n D a t m
    · rw [G.coin_equal h]
      exact (isNormal_opow one_lt_omega0).strictMono
        ((G.bounded f ⟨_,_,h⟩).trans (lt_add_of_pos_right _ one_pos))
    rw [coin,if_neg h]
    exact opow_pos _ omega0_pos

theorem mass_lt (f : G.fits n D) (a t : ℕ) : G.mass n D a t<G.scale := G.total_lt f a t n
theorem spacing_pos : 0<G.spacing := opow_pos _ omega0_pos

theorem space (i : ℕ) : G.spacing * (i:O) < G.budget := by
  rw [budget,opow_add,opow_one]
  exact (isNormal_mul_right G.spacing_pos).strictMono (natCast_lt_omega0 i)

def reserve (f : G.fits n D) (h : G.budget≤depth β) : Account G n D (depth β) where
  fit := f
  tag _ i := G.spacing * (i:O)
  up _ e _ := (isNormal_mul_right G.spacing_pos).strictMono (Nat.cast_lt.mpr e)
  cap _ := (G.space _).trans_le h
  carry _ _ _ := le_rfl
  same _ _ _ _ := rfl
  room := by
    intro a x t e _
    have q := (G.core f).low.diag (e.le.trans_lt e.valid)
    apply le_trans (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (G.mass_lt f a t).le))
    unfold spacing
    rw [←Ordinal.mul_succ,Order.succ_eq_add_one,←Nat.cast_add_one,Nat.sub_add_cancel q]

variable {p γ : Point (s+1)}
theorem uniform (f : G.fits n D) (h : G.budget≤depth β)
    (e : β<p) (l : p<τ) (w : Edge p τ γ) : Nonempty (Plan G n D β τ) := by
  obtain ⟨z⟩ := Dynamic.many e l w n
  let A := G.reserve f h
  exact ⟨A,z.row,z.above,z.below,z.inc,
    fun p q _ v => Dynamic.weaken
      (cheap (A.tag_cap (p.trans q) (v.trans ((G.core f).low.bound p q)))) (z.edge p q),
    fun g => z.edge g.lt g.last⟩

#print axioms uniform
end Book
end
end Twin
end GapStudy.GapNext.Leaf
