import YNext.Width
import IBLPShift.Back

/-! Seeking any ancestor by index 1 alone. This is valid throughout the
030 tree, including when the specified row is hidden in a side branch.
No numerical bound on the number of reads is presumed. -/
namespace YNext
open IBLP IBLP.WF030 IBLP.Shift

variable {X Y : Diagram} {r s t : Line} {x y z u v n : ℕ}

inductive Seek (X : Diagram) : Line → Line → Prop where
  | refl (r : Line) : Seek X r r
  | step {r u t : Line} : Rewind X r u → Seek X u t → Seek X r t

namespace Seek

theorem trans (a : Seek X r s) (b : Seek X s t) : Seek X r t := by
  induction a with
  | refl => exact b
  | step e _ ih => exact .step e (ih b)

theorem one (w : Rewind X r s) : Seek X r s := .step w (.refl _)

theorem reads (a : Seek X r s) : Reads X r s := by
  induction a with
  | refl => exact .here _
  | step e _ ih => exact e.reads.trans ih

theorem regular (p : OK X r) : Regular (X++[r]) r (X.length+1) := by
  have e := Regular.of_path p (i:=X.length+1) ⟨Nat.succ_pos _,by simp⟩
  rw [last_new X r rfl] at e
  exact e

theorem kept (a : Rewind X r s) (l : 1<r.count) : s.father=r.father := by
  have sh := a.valid.form
  have e := ((regular a.valid).last_cell l).initial (List.prefix_append X [r]) a.valid.bound
  have c : Cell r (r.atN (r.count-2)) r.pivot r.father :=
    ⟨_,by omega,rfl,by rw [Line.pivot,show r.count-2+1=r.count-1 by omega],sh.dstFather l⟩
  rw [a.father,e.father]
  exact a.valid.active_point c

theorem parent_aux (a : Acc Child Y) :
    ∀ r, Y=X++[r] → OK X r → Seek X r (two r.father (X.length+1)) := by
  induction a with
  | intro Y _ ih =>
    intro r e p
    rcases Nat.eq_or_lt_of_le p.form.posCount with l|l
    · have d := pair_of p.source l.symm
      rw [d];exact .refl _
    have hr := (regular p).last_cell l
    obtain ⟨s,w⟩ := p.rewind (Nat.zero_lt_of_lt hr.lt)
    have child : Child (X++[s]) Y := by
      rw [e]
      exact ⟨by simp,1,w.act.symm⟩
    rw [←kept w l]
    exact .step w (ih _ child s rfl w.out)

theorem parent (p : OK X r) : Seek X r (two r.father (X.length+1)) :=
  parent_aux p.sound.acc r rfl p

theorem down (p : OK X (two y (X.length+1))) (e : Qedge X x y) :
    Seek X (two y (X.length+1)) (two x (X.length+1)) := by
  obtain ⟨s,d⟩ := p.rewind (Nat.zero_lt_of_lt e.lt)
  have a : s.father=x := by
    rw [d.father]
    change Shift.move X _ (line X y).father=_
    rw [e.father,move_pair X y _ e.lt]
  exact .step d (by rw [←a];exact parent d.out)

theorem along (p : OK X (two y (X.length+1))) (a : Under X x y) :
    Seek X (two y (X.length+1)) (two x (X.length+1)) := by
  induction a with
  | refl => exact .refl _
  | step _ e ih =>
    have q := down p e
    exact q.trans (ih (p.read q.reads))

theorem ancestor (p : OK X r) (a : Under X x r.father) :
    Seek X r (two x (X.length+1)) :=
  (parent p).trans (along (p.read (parent p).reads) a)

theorem point (p : OK X r) (m : x ∈ r.pts) (b : x<X.length+1) :
    Seek X r (two x (X.length+1)) :=
  ancestor p (((regular p).older m b).trim (List.prefix_append _ _) (Nat.le_of_lt_succ p.form.left))

theorem arrive (p : OK X r) (a : Under X x r.father) (pos : 0<x) :
    ∃ s, Seek X r s ∧ Rewind X (two x (X.length+1)) s := by
  have u := ancestor p a
  obtain ⟨s,v⟩ := (p.read u.reads).rewind pos
  exact ⟨s,u.trans (one v),v⟩

/-- A row whose pivot is a triple exposes an arbitrarily late
three-point control on the images of its first two addresses. -/
theorem blue {i j k : ℕ} (p : OK X r) (a : Under X x r.father) (lo : k<x)
    (base : line X k=three i j k)
    (c : Cell (line X x) i j y) (d : Cell (line X x) j k z)
    (piv : (line X x).pivot=k) : Seek X r (three y z (X.length+1)) := by
  obtain ⟨s,q,v⟩ := arrive p a (by omega)
  have f : s.pivot=k := by
    rw [v.pivot];change Shift.move X _ (line X x).pivot=_
    rw [piv,move_pair _ _ _ lo]
  have s0 : Shape (line X x) x := v.src.sh
  have ij := c.lt s0
  have jk := d.lt s0
  have kp : 0<k := by omega
  have g := v.cell c
  have h := v.cell d
  rw [move_pair X x _ (by omega),move_pair X x _ (by omega),move_pair X x _ (c.old s0)] at g
  rw [move_pair X x _ (by omega),move_pair X x _ lo,move_pair X x _ (d.old s0)] at h
  obtain ⟨t,w⟩ := v.out.rewind (by rw [f];exact kp)
  have e : t=three y z (X.length+1) := by
    rw [w.triple (by rw [f,base];rfl) (by rw [f,base]),f,base]
    change three (Shift.move X s i) (Shift.move X s j) _=_
    rw [v.out.active_point g,v.out.active_point h]
  rw [←e]
  exact q.trans (one w)

end Seek
#print axioms Seek.parent
#print axioms Seek.ancestor
#print axioms Seek.blue
end YNext
