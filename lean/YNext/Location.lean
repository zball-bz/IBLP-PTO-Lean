import YNext.Tree

/-! Locate interfaces intersecting the part of the old parent path
moved to the seam. A complete source chain ending in the moving
interval has zero offset. For a general prefix the offset is nonnegative. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

theorem Straight.pn_mem (e : Straight X r n) (side : Bool) (l : t≤dim r) :
    pn r side t ∈ r.pts := by
  cases side
  · exact e.left (l.trans (by rw [e.count];omega))
  exact e.right l

theorem Straight.pn_under (e : Straight X r n) (side : Bool) (l : t≤dim r) :
    Under X (pn r side t) n := e.filled _ (e.pn_mem side l)

theorem Audit.port_eq (a : Audit X) (h : Site X i) (l : 0<t)
    (b : t ≤ dim (line X i)) : dim (line X ((line X i).dst t))=t := by
  rcases b.eq_or_lt with e|e
  · rw [e,(a.row h).tip]
  exact (a.ports h l e).1

theorem Audit.back_eq (a : Audit X) (h : Site X i) (l : 0<t)
    (b : t ≤ dim (line X i)) (v : j≤t) :
    (line X ((line X i).dst t)).dst j=(line X i).dst j := by
  have d := a.row ((a.row h).atPos l b)
  have e := a.port_eq h l b
  generalize arg : (line X i).dst t = z at d e
  have g := d.back
  rw [e] at g
  have f := d.tip
  rw [e] at f
  exact g.align ((a.row h).back.slice b) (f.trans arg.symm) v v rfl

theorem range_align {f g : ℕ → ℕ} (A : Track X f m) (B : Track X g n)
    (p : f m=g n) (start : ∀ t, 0<t → t≤m → f t≠g 0) : m≤n := by
  by_contra! l
  exact start (m-n) (by omega) (by omega) (A.align B p (by omega) (by omega) (by omega))

end YNext
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

namespace Cut
local notation "C" => active X
local notation "P" => Line.pivot (active X)
local notation "L" => Line.minPt (active X)
local notation "N" => X.length
local notation "K" => dim (active X)
local notation "W" => IBLP.copy X
local notation "σ" => shiftPt X
variable (a : Cut X)
include a

theorem left_tip : Under X L P := a.top.frontTrack.between (Nat.zero_le _) le_rfl

theorem under_boundary (l : P≤ i) (u : i≤N) : Under X L i :=
  a.left_tip.trans (a.allUnder l u)

theorem reaches {f : ℕ → ℕ} (T : Track X f n) (h : Under X (f n) i)
    (l : P≤ i) (u : i≤N) (b : f 0<L) (t : L≤f n) :
    ∃ j, 0<j ∧ j≤n ∧ f j=L := by
  obtain ⟨j,z,v⟩ := T.index ((a.under_boundary l u).left h t) b.le
  exact ⟨j,Nat.pos_of_ne_zero (by intro e;rw [e] at v;omega),z,v⟩

theorem moved_position {d : Bool} (l : P≤ i) (u : i≤N) (v : t ≤ dim (line X i))
    (e : pn (line X i) d t = (C).atN j) (q : j<K) :
    t ≤ j ∧ ∀ p, p≤t → pn (line X i) d p=(C).atN (j-t+p) := by
  have b := a.row (a.live l u)
  have T := (b.chain d).slice v
  have B := a.top.frontTrack.slice q.le
  have k : t ≤ j :=
    range_align T B e (fun _ m r w =>
      a.block (Nat.zero_lt_of_lt q) l u (by rw [Line.minPt,←w];exact b.touch m (r.trans v)))
  exact ⟨k,fun p r => T.align B e r (by omega) (by omega)⟩

theorem moved_source (l : P≤ i) (u : i≤N) (pos : 0<dim (line X i)) (e : (line X i).pivot=(C).atN j) (q : j<K) :
    dim (line X i)=j ∧ (line X i).minPt=L := by
  have h := a.live l u
  obtain ⟨g,w⟩ := a.moved_position (d:=false) l u le_rfl e q
  have y := w 0 (Nat.zero_le _)
  change (line X i).minPt=(C).atN _ at y
  rcases g.eq_or_lt with b|b
  · exact ⟨b,by rw [y,b,Nat.sub_self,Nat.zero_add];rfl⟩
  · have m : Under X (line X i).pivot N := by
      rw [e]
      exact (a.top.frontTrack.between q.le le_rfl).trans a.top.root
    exact (a.wallTop h pos m (.inl ⟨_,by omega,by rw [a.top.count];omega,y.symm⟩)).elim

theorem source_position (l : P≤ i) (u : i≤N) (p : 0<dim (line X i))
    (lo : L ≤ (line X i).pivot) (hi : (line X i).pivot < P) :
    dim (line X i)<K ∧ (line X i).minPt=L ∧
      (line X i).pivot=(C).atN (dim (line X i)) := by
  have r := a.row (a.live l u)
  have d := a.send_dom r.root l u
  obtain ⟨j,q,e⟩ := (a.cases_low d hi).resolve_left (Nat.not_lt.mpr lo)
  obtain ⟨g,k⟩ := a.moved_source l u p e.symm q
  exact ⟨g.trans_lt q,k,by rw [g,e]⟩

theorem dst_cross (l : P≤ i) (u : i≤N) (q : 2 ≤ dim (line X i))
    (b : (line X i).dst 1<P) :
    ∃ j, 2≤j ∧ j ≤ dim (line X i) ∧ (line X i).dst j=P ∧ dim (line X P)=j := by
  have e := a.live l u
  have h := a.row e
  obtain ⟨k,v,m⟩ := h.back.index (by rw [h.tip];exact a.allUnder l u)
    ((h.back.strict (by decide : 0<1) (by omega)).le.trans b.le)
  have z : 2≤k := by
    by_contra! d
    have t := (h.back.between (show k≤1 by omega) (by omega)).le
    omega
  exact ⟨k,z,v,m,by rw [←m];exact a.port_eq e (by omega) v⟩

theorem high_cross (l : P≤ i) (u : i≤N) (p : 0<K)
    (q : 2 ≤ dim (line X i)) (b : (line X i).dst 1<P) :
    2≤K ∧ K ≤ dim (line X i) ∧ (line X i).dst K=P ∧
    ∀ j, j≤K → (line X i).dst j=(C).atN j := by
  obtain ⟨t,h,k,e,m⟩ := a.dst_cross l u q b
  have v : t=K := by
    rcases (a.side p).1 with w|w|w <;> omega
  rw [v] at h k e
  exact ⟨h,k,e,fun j r =>
    ((a.row (a.live l u)).back.slice k).align a.top.frontTrack e r r rfl⟩

theorem crossed_positive (l : P≤ i) (u : i≤N) (p : 0<K) (w : 0<t)
    (z : t < dim (line X i)) (e : (line X i).dst t<P) :
    t<K ∧ (line X i).dst t=(C).atN t := by
  have h := (a.row (a.live l u)).back
  have y := (h.between w z.le).le.trans_lt e
  obtain ⟨_,k,b,f⟩ := a.high_cross l u p (by omega) y
  have q : t<K := by
    by_contra! n
    have m := (h.between n z.le).le
    omega
  exact ⟨q,f _ q.le⟩

#print axioms source_position
#print axioms high_cross
end Cut
end YNext
