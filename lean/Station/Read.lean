import Station.Room

/-! The single actual index-one operation in each of the four
orientations of successive rows. With a vertical outside and
horizontal inside the result is the shifted horizontal row. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
open YNext.Band (Face)
variable {m s i j t u v w k l n x y : ℕ} {f g F G : Fn} {B : Book}
  {X : Diagram} {r q : Line}

theorem Increasing.cell_strict (e : Increasing i j f) (h : s≤m+1) (l : x<cell m i s) :
    span m f x < cell m j s := by
  have d := e.agree.span (m:=m)
  have r := (span_strict (m:=m) e.extend) l
  rwa [d _ (l.le.trans (cell_mono le_rfl h)),span_cell _ _ _ h,limit_now] at r

theorem echo (e : Rewind X r q) (p : Face (line X r.pivot) f g l)
    (d : Qedge X (F l) (F (l+1)))
    (a : ∀ z, z≤l+1 → move X r (f z)=F z)
    (b : ∀ z, z<l → move X r (g z)=G z) : Face q F G l := by
  have t : Qedge X (move X r (line X r.pivot).pivot) (move X r (line X r.pivot).center) := by
    rw [p.pivot,p.center,a l (Nat.le_succ _),a _ le_rfl]
    exact d
  obtain ⟨v,w⟩ := rewind_next e t
  refine ⟨by rw [w];exact p.large,by rw [e.min,p.left,a _ (Nat.zero_le _)],
    by rw [e.pivot,p.pivot,a _ (Nat.le_succ _)],
    by rw [v,p.center,a _ le_rfl],?_⟩
  intro i l'
  have h := e.cell (p.cell i l')
  rwa [a i (by omega),a (i+1) (by omega),b i l'] at h

theorem signal_flat (a : s≤m) (p : Face r (fun t => (B u).atN (wall m i+t))
    (fun t => G (wall m j+t)) (1+s)) (e : f i=j) :
    Signal m B s u i u f G r := by
  have l : ∀ x y, wall m x+(1+y)=cell m x y := fun _ _ => (Nat.add_assoc ..).symm
  refine ⟨p.large,by rw [p.left,beginAt,if_pos rfl,Nat.add_zero],
    by rw [p.pivot,l],by rw [p.center,Nat.add_assoc,l],?_⟩
  intro x z h
  rw [beginAt,if_pos rfl] at z
  obtain ⟨t,rfl⟩ : ∃ t, x=wall m i+t := ⟨x-wall m i,by omega⟩
  have u : t<1+s := by unfold cell at h;omega
  rw [span_at _ _ _ (wallOffset (Nat.le.step a) u),e,Nat.add_assoc]
  exact p.cell _ u

namespace Room
variable (a : Room m B X w k) (p : Loose m B s v j w k g)
  (d : Signal m B s v j w g G r) (e : Rewind X r q)
  (z : ∀ i, i<wall m k → G i=(B w).atN i)
include a p d e z

theorem read (l : Direct m B s u i v j f) (t : v=w ∨ u<v) :
    Signal m B s u i w (g ∘ f) G q := by
  have b := a.crossing p d l
  have old := fun {x} => a.fixed p d l.wire t (x:=x)
  have h := a.end_before (l.wire.loose.comp p)
  have y : Qedge X (move X r (line X r.pivot).pivot) (move X r (line X r.pivot).center) := by
    rw [b.cut,b.next,old (x:=cell m i s) (Nat.le_succ _),old le_rfl]
    exact h.track.edge (cell m i s) (Nat.lt_succ_self _)
  obtain ⟨l0,l1⟩ := rewind_next e y
  have l2 : beginAt m u i w = beginAt m u i v := by
    have := p.levels
    unfold beginAt;split <;> split <;> omega
  have left : beginAt m u i v ≤ cell m i (s+1) := by
    unfold beginAt;split;exact (wall_lt ..).le;omega
  refine ⟨by rw [l1];exact b.big, by rw [e.min,b.min,old left,l2],
    by rw [e.pivot,b.cut,old (x:=cell m i s) (Nat.le_succ _)],
    by rw [l0,b.next,old le_rfl],?_⟩
  intro x h h'
  rw [l2] at h
  have t0 := e.cell (b.pairs x h h')
  rw [old (by rw [cell_next];omega : x≤cell m i (s+1)),old (by rw [cell_next];omega : x+1≤cell m i (s+1)),
    a.sends p d e.valid z (l.wire.inc.cell_strict l.wire.grade h')] at t0
  rwa [span_comp]

theorem slide (l : Direct m B s v i v j f) (_t : v<w) :
    Signal m B s w (g i) w (jump (g i) k) G q := by
  have hj := l.wire.progress rfl
  have hk := p.inc.early hj
  have step := (l.wire.horiz rfl).2.1
  have h := a.end_before (Wire.across B w step hk).loose
  have old := a.crossing p d l
  have input := old.horizontal rfl l.wire.grade l.wire.last
  have first (z' : ℕ) (u : z'≤1+s+1) :
      move X r ((B v).atN (wall m i+z'))=(B w).atN (wall m (g i)+z') := by
    have b : wall m i+z' < wall m j := by
      have l := early (m:=m) hj
      unfold peak cell at l
      omega
    rw [a.sends p d e.valid z (b.trans (wall_lt ..)),span_at _ _ _ (by unfold width;omega),z]
    have j := early (m:=m) hk
    unfold peak cell at j;omega
  have second (x : ℕ) (u : x<1+s) :
      move X r ((B v).atN (wall m j+x))=G (wall m k+x) := by
    rw [d.send_wall e.valid p.grade u,p.inc.last]
  apply signal_flat step _ (jump_at hk.le)
  apply echo e input _ first second
  rw [← Nat.add_assoc _ _ (1:ℕ),← Nat.add_assoc _ 1 s]
  exact h.track.edge (cell m (g i) s) (Nat.lt_succ_self _)

end Room
#print axioms Room.read
#print axioms Room.slide
end GapStudy.Station
