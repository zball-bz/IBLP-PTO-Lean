import GapNext.TwinInitial

/-! The first nonzero point in a five-column strict-root order suffices for every finite nesting depth. Each iteration only needs one more bounded interval below the same point. -/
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
open GapStudy.GapNext.Dynamic (original initial_lt initial_edge)

theorem local_edge {α : O} (e : α<depth anchor) :
    ∃ β p τ γ : Point 5, α=depth β ∧ β<p ∧ p<τ ∧ τ<γ ∧ γ<anchor ∧ Edge p τ γ := by
  obtain ⟨β,h⟩ := typein_surj (α:=Point 5) (· < ·) (e.trans (typein_lt_type _ _))
  have l : β<anchor := (typein_lt_typein (α:=Point 5) (· < ·)).mp (h.trans_lt e)
  obtain ⟨p,τ,γ,b,i,j,k,v⟩ := Dynamic.reflect (p:=original 0 (by decide))
    (y:=original 2 (by decide)) (z:=bound) (w:=original 4 (by decide))
    (initial_lt _ _ (by decide) _) (initial_lt _ _ (by decide) _)
    (initial_lt _ _ (by decide) _) (initial_edge _ _ _ (by decide) (by decide) _)
    (initial_edge _ _ _ (by decide) (by decide) _) l
  exact ⟨_,_,_,_,h.symm,b,i,j,k,v⟩

theorem next_below {α : O} (e : α<depth anchor) : α+1<depth anchor := by
  obtain ⟨_,_,_,_,rfl,b,i,j,k,_⟩ := local_edge e
  rw [←Order.succ_eq_add_one]
  exact (Order.succ_le_iff.mpr (Dynamic.depth_lt b)).trans_lt (Dynamic.depth_lt (i.trans (j.trans k)))

theorem power_below {α : O} (e : α<depth anchor) : ω^α<depth anchor := by
  obtain ⟨_,_,_,_,rfl,b,i,j,k,v⟩ := local_edge e
  exact (((isNormal_opow one_lt_omega0).strictMono (Dynamic.depth_lt b)).trans_le
    (Dynamic.power v i)).trans (Dynamic.depth_lt (j.trans k))

theorem budget_limit {G : Book} (e : G.limit<depth anchor) : G.budget<depth anchor :=
  power_below (next_below (power_below (next_below e)))

theorem bigger {G : Gauge} (e : G.limit<depth anchor) :
    ∃ G' : Gauge, G'.limit<depth anchor ∧ ∀ {n D}, G.Fits n D → G'.domain n D := by
  obtain ⟨β,p,τ,γ,a,b,i,j,k,v⟩ := local_edge (budget_limit (G:=G.book) e)
  let A := G.book.extend β τ (fun _ _ => trivial) (fun h => G.book.uniform h a.le b i v)
  exact ⟨A,next_below (Dynamic.depth_lt (j.trans k)),fun h => h⟩

theorem iterative (n : ℕ) :
    ∃ G : Gauge, G.limit<depth anchor ∧ ∀ {m D}, m<n → Shape m D → G.domain m D := by
  induction n with
  | zero =>
    exact ⟨Gauge.start,(zero_lt_one.trans one_lt_omega0).trans anchor_ok.1,fun h => by omega⟩
  | succ n ih =>
    obtain ⟨G,e,b⟩ := ih
    obtain ⟨G',p,q⟩ := bigger e
    refine ⟨G',p,?_⟩
    intro m D a d
    apply q
    refine ⟨d,?_⟩
    intro z w
    exact b ((width_lt w.last D).trans_le (Nat.le_of_lt_succ a)) (d.slice w.last)

theorem holds (d : Shape n D) :
    ∃ G : Gauge, G.limit<depth anchor ∧ G.domain n D := by
  obtain ⟨G,p,q⟩ := iterative (n+1)
  exact ⟨G,p,q (Nat.lt_succ_self _) d⟩

#print axioms holds
end
end Twin
end GapStudy.GapNext.Leaf
