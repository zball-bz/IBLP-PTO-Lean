import YNext.Stretch

/-! A vertical copy is specified by its endpoints and the actual source
cells. Since every interval on the source side is a parent edge, these
data survive arbitrary insertions without recomputing the star set. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y : Diagram} {k : Block} {r : Line} {f g F G : ℕ → ℕ}
variable {a b c d e i j l m n q t u v x y z : ℕ}


structure Face (r : Line) (f g : ℕ → ℕ) (l : ℕ) : Prop where
  large : 1<r.period
  left : r.minPt=f 0
  pivot : r.pivot=f l
  center : r.center=f (l+1)
  cell : ∀ i, i<l → Cell r (f i) (f (i+1)) (g i)

abbrev Vertical (X : Diagram) (f g : ℕ → ℕ) (l : ℕ) :=
  Face (line X (g l)) f g l

theorem Face.congr (w : Face r f g l)
    (left : ∀ i, i≤l+1 → F i=f i) (right : ∀ i, i<l → G i=g i) :
    Face r F G l := by
  refine ⟨w.large,w.left.trans (left _ (by omega)).symm,w.pivot.trans
    (left _ (by omega)).symm,w.center.trans (left _ le_rfl).symm,?_⟩
  intro i h
  rw [left _ (by omega),left _ (by omega),right _ h]
  exact w.cell _ h

theorem Vertical.congr (w : Vertical X f g l)
    (left : ∀ i, i≤l+1 → F i=f i) (right : ∀ i, i≤l → G i=g i) :
    Vertical X F G l := by
  unfold Vertical
  rw [right _ le_rfl]
  exact Face.congr w left fun _ h => right _ h.le

theorem Vertical.change (w : Vertical X f g l) (e : line Y (g l)=line X (g l)) :
    Vertical Y f g l := by unfold Vertical;rw [e];exact w

theorem Vertical.trim (w : Vertical X f g l) (b : Y <+: X)
    (pos : 0<g l) (le : g l≤Y.length) : Vertical Y f g l :=
  w.change (lineInitial b le pos).symm

theorem Vertical.extend (w : Vertical X f g l) (b : X <+: Y)
    (pos : 0<g l) (le : g l≤X.length) : Vertical Y f g l :=
  w.change (lineInitial b le pos)

namespace Face
variable (w : Face (k.row v) f g l) (h : AtBlock k) (p : k.InScan v (k.row v))
  (s : Stretch k f F a d (l+1)) (tgt : Aligned k g G a d l)
include w h p s

omit s in
theorem padding : k.pad v=inner (out k) (k.φ (f l)) (k.φ (f (l+1))) := by
  rw [h.pad_eq p.lo p.hi,if_neg w.large.ne',w.pivot,w.center]

theorem pad_length : (k.pad v).length=more a d l := by
  rw [padding w h p]
  exact s.inner_len (Nat.lt_succ_self _)

theorem side (u : j≤more a d l+1) : k.side v j=F (liftAt a d l+j) := by
  rw [Block.side,w.pivot,w.center,padding w h p]
  exact s.inner_val (Nat.lt_succ_self _) u

include tgt
theorem lifted_cell (li : i<l) (lj : j≤more a d i) :
    Cell (k.full v) (F (liftAt a d i+j)) (F (liftAt a d i+j+1))
      (G (liftAt a d i+j)) := by
  have lt := Nat.lt_succ_of_lt li
  have c := w.cell _ li
  have a := h.mapped_column p c (j:=j)
    (by rw [Exact.fill h p c,s.inner_len lt];exact lj)
  rw [Exact.fill h p c,s.inner_val lt (by omega),s.inner_val lt (by omega)] at a
  rw [tgt _ li.le _ lj,Nat.add_assoc]
  exact a

theorem grow (endAt : g l=v) (lj : j≤more a d l) :
    Face (line (out k) (k.φ v+j)) F G (liftAt a d l+j) := by
  have t : j≤(k.pad v).length := by rw [pad_length w h p s];exact lj
  obtain ⟨piv,cen,low,_,old,fresh⟩ := h.family_growth p t
  refine ⟨?_,?_,?_,?_,?_⟩
  · have fd := h.actual_family p.lo p.hi (h.compatible p).largeOut
    rw [h.at_out p.lo p.hi t,(fd.parts t).1]
    have := fd.size
    omega
  · have r0 := s.mark 0 (by omega)
    rw [lift_low s.pos] at r0
    exact low.trans ((congrArg k.φ w.left).trans r0.symm)
  · exact piv.trans (side w h p s (by omega))
  · rw [Nat.add_assoc]
    exact cen.trans (side w h p s (by omega))
  intro b l'
  rcases locate_last s.pos l' with ⟨i,z,lo,hi,rfl⟩|⟨z,q,rfl⟩
  · exact old _ _ _ (lifted_cell w h p s tgt lo hi)
  have c := fresh z q
  rw [side w h p s (by omega),side w h p s (by omega)] at c
  rw [tgt _ le_rfl _ (q.le.trans lj),endAt,Nat.add_assoc]
  exact c

end Face

theorem Vertical.grow (w : Vertical k.X f g l) (h : AtBlock k)
    (lo : k.P≤g l) (hi : g l<k.X.length)
    (s : Stretch k f F a d (l+1)) (tgt : Aligned k g G a d l)
    (lj : j≤more a d l) : Vertical (out k) F G (liftAt a d l+j) := by
  unfold Vertical
  rw [tgt _ le_rfl _ lj]
  exact Face.grow (v:=g l) w h (h.complex lo hi w.large) s tgt rfl lj

#print axioms Vertical.grow
end YNext.Band
