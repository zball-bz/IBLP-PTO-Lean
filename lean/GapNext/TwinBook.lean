import GapNext.TwinTicks

/-! An interface for local ranks. Only the paying second child needs strict decrease on the left. The class may specify which terminal charges are permitted. -/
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

structure Update (tick : ℕ → Scores → ℕ → O) (D : Scores) (u c k j : ℕ) : Prop where
  left : ∀ {z}, Second (u+1) D z → z<u →
    tick (u+(u-c)+1) (D.copy c u k j) z ≤ tick (u+1) D z
  right : ∀ {z}, Second (u+1) D z →
    tick (u+(u-c)+1) (D.copy c u k j) (old c u z) ≤ tick (u+1) D z
  payer : Second (u+1) D c →
    tick (u+(u-c)+1) (D.copy c u k j) c < tick (u+1) D c

structure Book where
  fits : ℕ → Scores → Prop
  permit : Scores → ℕ → ℕ → ℕ → ℕ → Prop
  token : ℕ → Scores → ℕ → O
  limit : O
  core : ∀ {n D}, fits n D → Core n D
  bounded : ∀ {n D}, fits n D → ∀ {z}, Second n D z → token n D z < limit
  cut : ∀ {n D}, fits n D → ∀ {m}, m≤n → fits m D ∧
    ∀ {z}, Second m D z → token m D z ≤ token n D z
  transfer : ∀ {n D E}, fits n D → Agree n D E → fits n E ∧
    ∀ {z}, Second n D z → token n E z = token n D z
  pay : ∀ {D u c k j}, fits (u+1) D → Move D u c k j → permit D u c k j →
    fits (u+(u-c)+1) (D.copy c u k j) ∧ Update token D u c k j

structure Billing (G : Book) (D : Scores) (u c k j : ℕ) : Prop extends Move D u c k j where
  eligible : G.permit D u c k j

noncomputable def Gauge.book (G : Gauge) : Book where
  fits := G.Fits
  permit _ _ _ _ _ := True
  token := G.localTick
  limit := G.limit
  core g := g.d.toCore
  bounded g _ s := G.bounded (g.read s)
  cut g _ l := ⟨g.trim l,G.cutTick g l⟩
  transfer g e := ⟨g.transfer e,fun s => (G.readTick g e s).2⟩
  pay g H _ := by
    let p : Charge _ _ _ _ _ := ⟨H,g.d.cheap⟩
    exact ⟨p.fits g,fun s l => (p.leftTick g s l).2,fun s => (p.oldTick g s).2,
      fun s => p.payerTick g s⟩

namespace Billing
variable {G : Book} (H : Billing G D u c k j) (F : G.fits (u+1) D)
include H F

theorem done : G.fits (u+(u-c)+1) (D.copy c u k j) := (G.pay F H.toMove H.eligible).1
theorem updated : Update G.token D u c k j := (G.pay F H.toMove H.eligible).2
#print axioms Gauge.book
end Billing

end Twin
end GapStudy.GapNext.Leaf
