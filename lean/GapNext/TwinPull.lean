import GapNext.TwinPressure

/-! A required exponent on either copy is paid for by a child at the original position. A newly exposed second child with no further overlap needs only the minimum reserve. -/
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

namespace Billing
variable {G : Book} (H : Billing G D u c k j) (F : G.fits (u+1) D)
include H F

theorem pull_before (l : a≤x) (f : x<u)
    (p : Pressure (u+(u-c)+1) (D.copy c u k j) a x t) :
    ∃ v, Pressure (u+1) D a x v ∧
      G.mass (u+(u-c)+1) (D.copy c u k j) a t≤G.mass (u+1) D a v := by
  rcases H.high_primary p.star with ⟨q,e⟩|⟨b,z,rfl,rfl,e⟩
  · exact ⟨t,Move.before e f p.active,H.left_mass F e q⟩
  have h := H.old_mass F e
  have r : b<c := by by_contra g;rw [old_of_ge (not_lt.mp g)] at l;omega
  rw [old_of_lt r] at p h ⊢
  rcases lt_or_ge z c with s|s
  · rw [old_of_lt s] at p h ⊢
    exact ⟨z,Move.before e f p.active,h⟩
  have q : Pressure (u+1) D b x c :=
    ⟨H.inside e r s, by
      rcases le_or_gt x c with a|a
      · exact .inl a
      exact .inr (H.d.reach a.le f.le H.un H.live)⟩
  refine ⟨c,q,?_⟩
  rcases s.lt_or_eq with s|rfl
  · have t : Second (u+1) D z :=
      ⟨b,c,q.star,e,s,H.d.reach s.le (Nat.le_of_lt_succ e.last) H.un H.live⟩
    exact h.trans ((G.plain F t b).le.trans G.mass_min)
  exact h

theorem pull_old (p : Pressure (u+(u-c)+1) (D.copy c u k j)
    (old c u a) (old c u x) t) :
    ∃ v, Pressure (u+1) D a x v ∧
      G.mass (u+(u-c)+1) (D.copy c u k j) (old c u a) t≤G.mass (u+1) D a v := by
  rcases H.high_primary p.star with ⟨q,e⟩|⟨b,z,w,rfl,e⟩
  · have r : a<c := by
      have := e.lt
      by_contra g
      rw [old_of_ge (not_lt.mp g)] at this
      omega
    rw [old_of_lt r] at p e ⊢
    exact ⟨t,H.shifted_target r e q p,H.left_mass F e q⟩
  obtain rfl := (monotone c u).injective w
  exact ⟨z,H.previous e p.active,H.old_mass F e⟩

#print axioms pull_before
#print axioms pull_old
end Billing
end Twin
end GapStudy.GapNext.Leaf
