import YNext.TreeClose

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)
variable {S T : ℕ}
namespace Stroke
variable (v₀ : Stroke F G K c S 2) (p₀ : Room F K S)
local notation "M" => shorten G F.width
include v₀ p₀


theorem released : Released F M K := ⟨G,c,S,p₀.endAt,⟨v₀⟩,rfl⟩

theorem small_pass (x y : ℕ) (q : y<S) : (M).arrow a x y ↔ F.arrow a x y := by
  rw [short_iff,v₀.left_edge q]
  exact and_iff_left (q.trans_le (Nat.le_of_succ_le p₀.endAt.le))

theorem remaining : Room M K S := by
  have e : S<F.width := Nat.lt_of_succ_le p₀.endAt.le
  refine ⟨short_strict v₀.target v₀.width,p₀.endAt,
    fun _ l => v₀.two p₀.two (l.trans_le v₀.width),
    fun _ _ l q => (v₀.small_pass p₀ _ _ q).mpr (p₀.pairs l q),?_⟩
  intro x h
  exact short_iff.mpr ⟨v₀.cross_root h (p₀.sent h) one_two,e⟩

theorem new_mark (v : x< c) : (M).arrow 2 x S := by
  have h := v₀.copied_arrow (p₀.pairs v v₀.cu)
  rw [v₀.static v,old_lt v,old_cut v₀.cu] at h
  exact short_iff.mpr ⟨h,Nat.lt_of_succ_le p₀.endAt.le⟩

theorem still (h : Gear F K S x a) : Gear M K S x a := by
  have e (s) : In M x s ↔ In F x s := by rw [In,v₀.before _ h.early];rfl
  exact ⟨h.early,h.prior,h.above,
    ⟨(e _).mpr h.endAt.leaf,fun s t => h.endAt.stop ((e _).mp t)⟩,
    h.bounded.trans_eq v₀.limit.symm,
    fun _ l q => (v₀.small_pass p₀ _ _ q).mpr (h.full l q)⟩

theorem retained {U : Row} (d : Bundle F K n a x y z U) (l : z<S) :
    Bundle M K n a x y z U :=
  ⟨d.left,d.right,d.band,(v₀.small_pass p₀ _ _ (d.right.trans l)).mpr d.first,
    (v₀.small_pass p₀ _ _ l).mpr d.second,(v₀.small_pass p₀ _ _ l).mpr d.tech⟩

end Stroke
#print axioms Stroke.remaining
#print axioms Stroke.new_mark
end
end YNext.TreeBook
