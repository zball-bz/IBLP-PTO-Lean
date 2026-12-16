import GapNext.TwinTiny

/-! A low predecessor strictly inside an upper star is on the same side of the copy as its endpoints. -/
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

namespace Move
variable (H : Move D u c k j)
include H

theorem old_live (e : x≤y) :
    0<D.copy c u k j 0 (old c u x) (old c u y) ↔ 0<D 0 x y := by
  rw [Scores.copy,Score.copy_old H.lt e,H.d.low.updated_pos (H.lt.trans H.un)]

theorem old_inner (s : Star D (u+1) x y) (a : old c u x<t) (b : t<old c u y)
    (p : 0<D.copy c u k j 0 t (old c u y)) :
    ∃ i, t=old c u i ∧ x < i ∧ i<y ∧ 0<D 0 i y := by
  have w : ∃ i, t=old c u i := by
    rcases lt_or_ge t c with e|e
    · exact ⟨t,(old_of_lt e).symm⟩
    rcases lt_or_ge t u with f|f
    · have g : x<c := by by_contra h;rw [old_of_ge (not_lt.mp h)] at a;omega
      have l : c≤y := by by_contra h;rw [old_of_lt (not_le.mp h)] at b;omega
      obtain ⟨rfl,rfl⟩ := H.forced s g l
      rw [Scores.copy,Score.copy_cross H.lt e f l,Score.seam,
        show Score.cap (D 0) u 0 0 0=0 from rfl,Nat.zero_min,Nat.zero_min] at p
      omega
    exact ⟨t-(u-c),by rw [old_of_ge (by omega)];omega⟩
  obtain ⟨i,rfl⟩ := w
  have r := (monotone c u).lt_iff_lt.mp b
  exact ⟨i,rfl,(monotone c u).lt_iff_lt.mp a,r,(H.old_live r.le).mp p⟩

theorem narrow (s : Star (D.copy c u k j) (u+(u-c)+1) x y)
    (a : x<t) (b : t<y) (p : 0<D.copy c u k j 0 t y) :
    Star (D.copy c u k j) (u+(u-c)+1) x t ∧ 1<D.copy c u k j 0 x x ∧
      ∀ {i}, x < i → i<t → D.copy c u k j 0 i t=0 := by
  rcases H.high_primary s with ⟨w,g⟩|⟨v,z,rfl,rfl,g⟩
  · rw [Scores.copy,Score.copy_internal w] at p
    obtain ⟨r,m,l⟩ := H.d.narrow g a b p
    rw [Scores.copy,Score.copy_internal (g.lt.trans w)]
    refine ⟨H.prefix_star r (b.trans w),m,?_⟩
    intro i h j
    rw [Score.copy_internal (b.trans w),l h j]
  obtain ⟨i,rfl,f,q,r⟩ := H.old_inner g a b p
  obtain ⟨e,m,l⟩ := H.d.narrow g f q r
  rw [H.height_shift (g.lt.trans g.last)]
  refine ⟨H.shifted e,by split <;> omega,?_⟩
  intro t d h
  exact Nat.eq_zero_of_not_pos fun p' => by
    obtain ⟨w,_,s,b',g'⟩ := H.old_inner e d h p'
    exact g'.ne' (l s b')

theorem pair_source (e : Pair (u+(u-c)+1) (D.copy c u k j) a t z) :
    (z<u ∧ Pair (u+1) D a t z) ∨
    ∃ b v w, a=old c u b ∧ t=old c u v ∧ z=old c u w ∧ Pair (u+1) D b v w := by
  obtain ⟨f,l,p,q⟩ := e
  rcases H.high_primary l with ⟨r,g⟩|⟨b,w,rfl,rfl,g⟩
  · rw [Scores.copy,Score.copy_internal r] at q
    exact .inl ⟨r,(H.d.narrow g f.lt p q).1,g,p,q⟩
  obtain ⟨v,rfl,s,b',g'⟩ := H.old_inner g f.lt p q
  exact .inr ⟨_,_,_,rfl,rfl,rfl,(H.d.narrow g s b' g').1,g,b',g'⟩

theorem second_source (e : Second (u+(u-c)+1) (D.copy c u k j) z) :
    (z<u ∧ Second (u+1) D z) ∨ ∃ w, z=old c u w ∧ Second (u+1) D w := by
  obtain ⟨a,t,e⟩ := e
  rcases H.pair_source e with ⟨l,p⟩|⟨_,_,w,_,_,rfl,p⟩
  · exact .inl ⟨l,_,_,p⟩
  exact .inr ⟨w,rfl,_,_,p⟩

#print axioms second_source
end Move
end Twin
end GapStudy.GapNext.Leaf
