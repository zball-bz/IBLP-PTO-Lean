import GapNext.ShutterBurst

/-! The same target receives all lower prices from a strictly increasing chain. Every earlier hub retains its whole height into every later one. -/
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

namespace Shutter
open Latch
namespace Twelve
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem broad (m n : ℕ) (l : m≤n) :
    board n 0 (hub m) (hub m)=3+m := by
  have v : hub m<endAt n := by unfold hub endAt off offset;omega
  exact (keep le_rfl v _).trans (level l)

theorem triangle (e : m≤l) (v : l≤n) :
    board n 0 (hub m) (hub l)=3+m := by
  have h : hub m≤hub l := by unfold hub off offset;omega
  have z : hub l<endAt n := by unfold hub endAt off offset;omega
  exact (keep h z 0).trans (full e v)

theorem towers (n : ℕ) :
    ∃ t : GeneratedExpr, rho (headAt 11)<rho t ∧ rho t<rho cap ∧
      ∃ z x, ∃ f : ℕ → ℕ, StrictMono f ∧
        (∀ i j, i≤j → j≤n → raw t 0 (f i) (f j)=3+i) ∧
        ∀ i, i≤n → Hazard t.val.values.length (raw t) z x (f i) ∧ raw t 0 (f i) x=3+i := by
  refine ⟨site (n+1),(result n).1,below n,last (n+1),endAt (n+1),hub,
    fun _ _ h => by unfold hub off offset;omega,?_,?_⟩
  · exact fun _ _ a b => triangle a (b.trans (Nat.le_succ n))
  intro i g
  have w := block (Nat.lt_succ_of_le g)
  exact ⟨w.1,w.2.1⟩

theorem no_height_bound (n : ℕ) :
    ¬ ∀ t : GeneratedExpr, rho t<rho cap →
      ∀ z x p, Hazard t.val.values.length (raw t) z x p → raw t 0 p x≤n := by
  intro h
  obtain ⟨t,_,r,z,x,f,_,_,g⟩ := towers n
  obtain ⟨u,v⟩ := g n le_rfl
  have := h t r _ _ _ u
  omega

#print axioms towers
#print axioms no_height_bound
end Twelve
end Shutter
end Twin
end GapStudy.GapNext.Leaf
