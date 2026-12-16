import YNext.Warp

/-! Vertical copying with many simultaneous widened intervals. -/
namespace YNext.Tower
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g F G M N S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

variable {tr : Warp}
namespace Frames
variable (w : Face (k.row v) f g l) (h : AtBlock k) (p : k.InScan v (k.row v))
  (s : Stretch k tr f F (l+1)) (tgt : Aligned k tr g G l)
include w h p s

omit s in
theorem padding : k.pad v=inner (out k) (k.φ (f l)) (k.φ (f (l+1))) := by
  rw [h.pad_eq p.lo p.hi,if_neg w.large.ne',w.pivot,w.center]

theorem pad_length : (k.pad v).length=tr.inc l := by
  rw [padding w h p]
  exact s.inner_len (Nat.lt_succ_self _)

theorem side (u : j≤tr.inc l+1) : k.side v j=F (tr l+j) := by
  rw [Block.side,w.pivot,w.center,padding w h p]
  exact s.inner_val (Nat.lt_succ_self _) u

include tgt
theorem lifted_cell (li : i<l) (lj : j≤tr.inc i) :
    Cell (k.full v) (F (tr i+j)) (F (tr i+j+1))
      (G (tr i+j)) := by
  have lt := Nat.lt_succ_of_lt li
  have c := w.cell _ li
  have a := h.mapped_column p c (j:=j)
    (by rw [Exact.fill h p c,s.inner_len lt];exact lj)
  rw [Exact.fill h p c,s.inner_val lt (by omega),s.inner_val lt (by omega)] at a
  rw [tgt _ li.le _ lj,Nat.add_assoc]
  exact a

theorem grow (endAt : g l=v) (lj : j≤tr.inc l) :
    Face (line (out k) (k.φ v+j)) F G (tr l+j) := by
  have t : j≤(k.pad v).length := by rw [pad_length w h p s];exact lj
  obtain ⟨piv,cen,low,_,old,fresh⟩ := h.family_growth p t
  refine ⟨?_,?_,?_,?_,?_⟩
  · have fd := h.actual_family p.lo p.hi (h.compatible p).largeOut
    rw [h.at_out p.lo p.hi t,(fd.parts t).1]
    have := fd.size
    omega
  · have r0 := s.mark 0 (by omega)
    rw [tr.zero] at r0
    exact low.trans ((congrArg k.φ w.left).trans r0.symm)
  · exact piv.trans (side w h p s (by omega))
  · rw [Nat.add_assoc]
    exact cen.trans (side w h p s (by omega))
  intro b l'
  rcases tr.locate_last l' with ⟨i,z,lo,hi,rfl⟩|⟨z,q,rfl⟩
  · exact old _ _ _ (lifted_cell w h p s tgt lo hi)
  have c := fresh z q
  rw [side w h p s (by omega),side w h p s (by omega)] at c
  rw [tgt _ le_rfl _ (q.le.trans lj),endAt,Nat.add_assoc]
  exact c

end Frames

theorem vertical (w : Vertical k.X f g l) (h : AtBlock k)
    (lo : k.P≤g l) (hi : g l<k.X.length)
    (s : Stretch k tr f F (l+1)) (tgt : Aligned k tr g G l)
    (lj : j≤tr.inc l) : Vertical (out k) F G (tr l+j) := by
  unfold Vertical
  rw [tgt _ le_rfl _ lj]
  exact Frames.grow (v:=g l) w h (h.complex lo hi w.large) s tgt rfl lj

#print axioms vertical
end YNext.Tower

