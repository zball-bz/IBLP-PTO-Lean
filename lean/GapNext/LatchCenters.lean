import GapNext.LatchIntervals

/-! Two nested intervals in a single six-column strict-root order. The inner one accommodates every finite two-child depth, and the outer one also accommodates a price for a blocked child. -/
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

namespace Latch

open GapStudy.GapNext.Dynamic (original initial_lt initial_edge)
noncomputable section
structure Center (a : Point (s+1)) : Prop where
  pos : 0<depth a
  next : ∀ {α : O}, α<depth a →
    ∃ β p τ γ : Point (s+1), α=depth β ∧ β<p ∧ p<τ ∧ τ<γ ∧ γ<a ∧ Edge p τ γ

theorem center (i : ℕ) (l : 0 < i) (h : i+3<s+1) :
    Center (original i (show i<s+1 by omega)) := by
  let a := original i (show i<s+1 by omega)
  refine ⟨(show 0≤depth (original 0 (show 0<s+1 by omega)) from bot_le).trans_lt
    (Dynamic.depth_lt (initial_lt _ _ l _)),?_⟩
  intro α e
  obtain ⟨β,v⟩ := typein_surj (α:=Point (s+1)) (· < ·) (e.trans (typein_lt_type _ _))
  have r : β<a := (typein_lt_typein (α:=Point (s+1)) (· < ·)).mp (v.trans_lt e)
  obtain ⟨p,τ,γ,b,c,d,k,g⟩ := Dynamic.reflect (p:=original 0 (show 0<s+1 by omega))
    (y:=original (i+1) (show i+1<s+1 by omega)) (z:=original (i+2) (show i+2<s+1 by omega))
    (w:=original (i+3) h)
    (initial_lt _ _ (by omega) _) (initial_lt _ _ (by omega) _)
    (initial_lt _ _ (by omega) _) (initial_edge _ _ _ (by omega) (by omega) _)
    (initial_edge _ _ _ (by omega) (by omega) _) r
  exact ⟨_,_,_,_,v.symm,b,c,d,k,g⟩

namespace Center
variable {x : Point (s+1)} (A : Center x)
include A

theorem successor {α : O} (e : α<depth x) : α+1<depth x := by
  obtain ⟨_,_,_,_,rfl,b,i,j,k,_⟩ := A.next e
  rw [←Order.succ_eq_add_one]
  exact (Order.succ_le_iff.mpr (Dynamic.depth_lt b)).trans_lt (Dynamic.depth_lt (i.trans (j.trans k)))

theorem power {α : O} (e : α<depth x) : ω^α<depth x := by
  obtain ⟨_,_,_,_,rfl,b,i,j,k,v⟩ := A.next e
  exact (((isNormal_opow one_lt_omega0).strictMono (Dynamic.depth_lt b)).trans_le
    (Dynamic.power v i)).trans (Dynamic.depth_lt (j.trans k))

theorem budget (G : Book) (e : G.limit<depth x) : G.budget<depth x :=
  A.power (A.successor (A.power (A.successor e)))

theorem bigger {G : Gauge} (e : G.limit<depth x) :
    ∃ G' : Gauge, G'.limit<depth x ∧ ∀ {n D}, G.Fits n D → G'.domain n D := by
  obtain ⟨β,p,τ,γ,a,b,i,j,k,v⟩ := A.next (A.budget G.book e)
  let L := G.book.extend β τ (fun _ _ => trivial) (fun h => G.book.uniform h a.le b i v)
  exact ⟨L,A.successor (Dynamic.depth_lt (j.trans k)),fun h => h⟩

theorem iterative (n : ℕ) :
    ∃ G : Gauge, G.limit<depth x ∧ ∀ {m D}, m<n → Shape m D → G.domain m D := by
  induction n with
  | zero => exact ⟨Gauge.start,A.pos,fun h => by omega⟩
  | succ n ih =>
    obtain ⟨G,e,b⟩ := ih
    obtain ⟨G',p,q⟩ := A.bigger e
    refine ⟨G',p,?_⟩
    intro m D a d
    apply q
    refine ⟨d,?_⟩
    intro z w
    exact b ((width_lt w.last D).trans_le (Nat.le_of_lt_succ a)) (d.slice w.last)

#print axioms iterative
end Center
end
end Latch
end Twin
end GapStudy.GapNext.Leaf
