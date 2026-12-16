/-
Proofs adapted from BareGap/Recover in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
The shift fixes the dummy prefix. The larger copied grid runs the same primitive arithmetic step.
-/
import Carry.OpenSeam

namespace OneY.PairPTO.Window.Relax.Serial.Wide
open ACA ACA.Geo ACA.Geo.Mixed Encodable
open ACA.Geo.Mixed.Standard (unpack num unpack_num)
open Scripts (Cmd Box Program read pack read_pack cut cutB cutB_pack legal primrec_read primrec_cutB)
variable {d m n z t l h c u i j k x y a p : ℕ} {D : Scores}


open Price (old old_of_ge old_of_lt old_strict old_lt)

theorem fire (q : Clean d m n D) (cu : c<u) (hu : u<n) (hk : k<d+1)
    (paid : j+1≤D k c u) (mark : (Serial.board d m).mark (num d (n+(u-c)) (update d D c u k j))) :
    (board d).Fire RawModel.full (d+1) (state m (num d n D))
      (state m (num d (n+(u-c)) (update d D c u k j))) := by
  let K : Fin (d+1) := ⟨k,hk⟩
  have most : j≤c := Nat.le_of_lt_succ
    (lt_of_lt_of_le (show j<D k c u from paid) (q.good.1 (by omega) cu.le hu))
  have high : K.val=d → j<m := by
    change k=d → _
    rintro rfl
    exact lt_of_lt_of_le (show j<D k c u from paid) (q.strict cu hu)
  have v := pay (w:=K) most cu hu high paid
  let C := lift m c
  let U := lift m u
  obtain ⟨a,p⟩ := RawModel.full.collect (f := old C U) trivial (lift m n)
  have s (x) (l : x < (board d).width (state m (num d n D))) : x < lift m n := by
    rwa [width] at l
  have nc : C<lift m n := by unfold C lift;omega
  have cut : old C U C = U := by unfold C U;rw [shift,old_of_ge le_rfl];congr;omega
  have dif : U-C=u-c := by unfold U C lift;omega
  refine ⟨K,_,C,U,a,v,(marked ..).mpr mark,?_,?_,?_,?_,?_,?_⟩
  · intro x e
    rw [width,p _ (s _ e)]
    have b : old C U x < lift m n+(U-C) := old_lt (s _ e)
    rwa [show lift m (n+(u-c))=lift m n+(U-C) from by unfold lift;omega]
  · intro x y xy yn
    rw [p _ (xy.trans (s _ yn)),p _ (s _ yn)]
    exact old_strict xy
  · intro x l
    rw [p _ (l.trans nc),old_of_lt l]
  · exact (p _ nc).trans cut
  · intro y uy en
    rw [width] at en
    have e : y<lift m n+(U-C) := by unfold lift at *;omega
    refine ⟨y-(U-C),by omega,by rw [width]; omega,?_⟩
    rw [p _ (by omega),old_of_ge (by omega)]
    omega
  intro i l x y e
  rcases source q cu hu (j:=j) (w:=i) (K:=K) e with f|⟨a,i,j,h,t,r,m'⟩|⟨a,z,f⟩
  · exact .inl f
  · obtain ⟨ai,ij,jn⟩ := shape _ _ _ _ _ _ h
    have m := s _ jn
    refine .inr (.inl ⟨a,i,j,h,?_,?_,?_⟩)
    · exact t.trans (p _ (ij.trans m)).symm
    · exact r.trans (p _ m).symm
    exact m'.trans_eq (p _ (ai.trans_lt (ij.trans m))).symm
  refine .inr (.inr ⟨a,z,?_⟩)
  rcases f with e|⟨l,j,h,r,m'⟩
  · exact .inl (e.trans (p _ nc).symm)
  obtain ⟨lc,_,jn⟩ := shape _ _ _ _ _ _ h
  exact .inr ⟨l,j,h,r.trans (p _ (s _ jn)).symm,m'.trans_eq (p _ (lc.trans_lt nc)).symm⟩

#print axioms fire
end OneY.PairPTO.Window.Relax.Serial.Wide
