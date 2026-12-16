import PanelPlan.Layers

namespace GapStudy.Chart
open IBLP IBLP.Shift Encodable ThreeSort.Local Arith Arith.Moves
noncomputable section
variable {X Y Z : Diagram} {k : IBLP.WF030.Block} {a b c h m n i j u v x y z L s t r : ℕ} {F J : ℕ → ℕ}
local notation "A" => genuine


open IBLP.Shift.AtBlock
namespace Crossing
variable (d : Crossing k n h m F)
local notation "T" => k.front (n+m+1)
include d

theorem length : (T).length=(k.front n).length+(m+1) := by
  have u := d.run.frontLength (Nat.le_trans (d.lo m) (Nat.le_succ _))
  have v := d.site (Nat.le_refl (m+1))
  have w := d.run.frontLength d.low
  apply Nat.add_right_cancel (m:=1)
  rw [u,←Nat.add_one, Nat.add_assoc n, v,←w,Nat.add_right_comm]

theorem front : k.front n <+: T := d.run.prior d.low (by omega)
theorem through : T <+: out k := d.run.front_out (d.low.trans (by omega)) d.high
theorem portion : Deck T ((k.front n).length+1) (k.φ h) m (k.φ ∘ F) := by
  rw [d.run.frontLength d.low]
  apply d.deck_out.restrict d.through
  · rw [d.length,←d.run.frontLength d.low];omega
  rw [←d.run.frontLength d.low];omega
end Crossing

theorem built_shift (r0 : Built j (k.front n) (k.φ ∘ F) L) (k0 : AtBlock k)
    (l : k.P≤n) (e : n+m<k.X.length) (d : Deck k.X n h m F) (z : m+2≤L) :
    Crossing k n h m F :=
  ⟨k0,d,l,e,fun i v => r0.edges (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le v) z)
    (k0.front_out l (by omega))⟩

theorem shift_close (r0 : Built j (k.front n) (k.φ ∘ F) (m+2)) (k0 : AtBlock k)
    (q : proper (out k)) (cost : m≤j)
    (l : k.P≤n) (e : n+m<k.X.length) (d : Deck k.X n (F (m+2)) m F)
    (next : n=F (m+3)) :
    Built j (k.front (n+m+1)) (k.φ ∘ F) (m+3) := by
  have b := built_shift r0 k0 l e d le_rfl
  exact r0.close cost (q.prefix b.through) b.front b.length b.portion
    ((k0.frontLength l).trans (congrArg _ next))

theorem shift_open (r0 : Built j (k.front n) (k.φ ∘ F) (m+3)) (k0 : AtBlock k)
    (q : proper (out k)) (cost : m≤j)
    (l : k.P≤n) (e : n+m<k.X.length) (d : Deck k.X n (F (m+3)) m F) :
    Built j (k.front (n+m+1)) (k.φ ∘ opposite (F (m+3)) n) (m+1) := by
  have b := built_shift r0 k0 l e d (Nat.le_succ _)
  apply (r0.opening cost (q.prefix b.through) b.front b.length b.portion).rename
  rintro (_|i) z
  · rfl
  rw [opposite,k0.frontLength l]
  exact (b.site (i:=i) (by omega)).symm

#print axioms shift_close
#print axioms shift_open

end
end GapStudy.Chart
