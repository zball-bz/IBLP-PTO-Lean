/-
Adapted from BareGap/Recover.lean in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Realize an unrestricted copy at its exact physical index, with a separate fixed public level.
-/
import Carry.FreeCopy

namespace OneY.PairPTO.Window.Relax.Serial
open ACA ACA.Geo ACA.Geo.Mixed
open ACA.Geo.Mixed.Standard (unpack num unpack_num)
open Scripts (Cmd Box Program read pack cut cutB cutB_pack legal primrec_read primrec_cutB)
open Encodable
variable {d m n z t l h c u j k : ℕ} {D : Scores}

open Price (old old_of_ge old_of_lt old_strict old_lt)

theorem fireBoard (q : Clean d m n D) (cu : c<u) (hu : u<n) (hk : k<d+1)
    (pay : j+1≤D k c u) (mark : (board d m).mark (num d (n+(u-c)) (update d D c u k j))) :
    (board d m).Fire RawModel.full d (num d n D)
      (num d (n+(u-c)) (update d D c u k j)) := by
  have v := Nat.le_of_lt_succ hk
  have atMost : j≤c := Nat.le_of_lt_succ
    (lt_of_lt_of_le (show j<D k c u from pay) (q.good.1 v cu.le hu))
  have l : level d k j<d+m := by
    unfold level
    split
    · omega
    have e : k=d := by omega
    subst k
    have := q.strict cu hu
    omega
  let K : Fin (d+m) := ⟨_,l⟩
  let b := addr d k j
  obtain ⟨a,p⟩ := RawModel.full.collect (f := old c u) trivial n
  have s (x) (l : x < (board d m).width (num d n D)) : x < n := by simpa using l
  have nc := cu.trans hu
  have cut : old c u c = u := by rw [old_of_ge le_rfl]; omega
  refine ⟨K,b,c,u,a,to_edge v atMost cu hu pay rfl,mark,?_,?_,?_,?_,?_,?_⟩
  · intro x e
    rw [width,p _ (s _ e)]
    exact old_lt (s _ e)
  · intro x y xy yn
    rw [p _ (xy.trans (s _ yn)),p _ (s _ yn)]
    exact old_strict xy
  · intro x l
    rw [p _ (l.trans nc),old_of_lt l]
  · exact (p _ nc).trans cut
  · intro y uy en
    rw [width] at en
    refine ⟨y-(u-c),by omega,by rw [width]; omega,?_⟩
    rw [p _ (by omega),old_of_ge (by omega)]
    omega
  intro i l x y e
  rcases recover q cu hu hk (j:=j) (w:=i) (K:=K) rfl e with f|⟨a,i,j,h,t,r,m'⟩|⟨a,z,f⟩
  · exact .inl f
  · obtain ⟨ai,ij,jn⟩ := shape _ _ _ _ _ _ _ h
    have m := s _ jn
    refine .inr (.inl ⟨a,i,j,h,?_,?_,?_⟩)
    · rwa [p _ (ij.trans m)]
    · rwa [p _ m]
    · rwa [p _ (ai.trans_lt (ij.trans m))]
  refine .inr (.inr ⟨a,z,?_⟩)
  rcases f with e|⟨l,j,h,r,m⟩
  · exact .inl (e.trans (p _ nc).symm)
  obtain ⟨lc,_,jn⟩ := shape _ _ _ _ _ _ _ h
  exact .inr ⟨l,j,h,r.trans (p _ (s _ jn)).symm,m.trans_eq (p _ (lc.trans_lt nc)).symm⟩

#print axioms fireBoard
end OneY.PairPTO.Window.Relax.Serial
