import YNext.TreeCover

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G : Frame} {x y z : Fin F.width} {a b c α β : Row} {d j i K L : ℕ}

/-! The left half of a cut has only one deadline. Path descent
and the entire movable right copy are handled separately. -/
structure Junction (F G : Frame) (β : Row) (c u : Fin F.width) where
  source : F.Normal
  target : G.Normal
  j : Fin G.width
  cut : j.val=u.val
  lower : ∀ α a, α<β → Path F α a u →
    ∃ b : Fin G.width, b.val=a.val ∧ Path G α b j
end
end YNext.TreeBook
