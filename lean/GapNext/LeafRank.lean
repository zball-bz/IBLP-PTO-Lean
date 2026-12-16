import GapNext.LeafStep
import GapBridge.YStar

/-! From the endpoint of a reflected assignment to the rank of the original
generated word. Both ranks use the unquotiented upstream definitions. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s : ℕ} {β γ τ : Point (s+1)}
noncomputable section

open OneY.Numeric
theorem accessible (t : Nonempty (Mark n D β τ)) : Acc (OneY.PairPTO.R 2) (n,D) := by
  induction τ using (show WellFounded ((· < ·) : Point (s+1) → _ → Prop) from wellFounded_lt).induction generalizing n D with
  | h τ ih =>
    constructor
    rintro ⟨m,E⟩ w
    obtain ⟨γ,l,q⟩ := Mark.round w t
    exact ih γ l q

theorem table_bound {b : ℕ × Scores} (a : Acc (OneY.PairPTO.R 2) b)
    (t : Nonempty (Mark b.1 b.2 β τ)) : a.rank ≤ depth τ := by
  induction a generalizing τ with
  | intro b _ ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨y,w⟩
    obtain ⟨γ,l,q⟩ := Mark.round w t
    exact Order.succ_le_iff.mpr ((ih y w q).trans_lt
      ((typein_lt_typein (α:=Point (s+1)) (· < ·)).mpr l))

theorem native_bound {t : GeneratedExpr} (sh : Native.Shallow 2 t.val)
    (rd : Native.Reads 2 t.val D)
    (m : Nonempty (Mark t.val.values.length D β τ)) : rho t ≤ depth τ :=
  (rank_ge_native (native_pays 2) (accessible m) sh rd).trans (table_bound _ m)

#print axioms native_bound
end
end GapStudy.GapNext.Leaf

