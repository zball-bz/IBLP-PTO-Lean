import IBLPShift.ReadFacts

/-! Shortening a control by following the column headers.  The proof
does not depend on how many other rows or hidden families separate
two successive columns. -/
namespace IBLP.Shift
open WF030
variable {X Y : Diagram} {r C s t : Line} {i j a b c x y z m v u p : Nat}

inductive Header (X : Diagram) : Nat → Nat → Prop where
  | first : Qedge X 0 1 → line X 1=two 0 1 → Header X 0 1
  | next {a b x y : Nat} : Header X a b → b<x → Qedge X x y →
      (line X y).pivot=b → (line X y).minPt=a → Cell (line X y) a b x → Header X x y

structure Wire (X : Diagram) (r : Line) (x y p a b : Nat) : Prop where
  min : r.minPt=x
  pivot : r.pivot=p
  start : Cell r x y a
  second : ∃ z, Cell r y z b
  last : Cell r (line X p).father p r.father

inductive Routed (X : Diagram) : Nat → Nat → Nat → Prop where
  | localRow {a b p : Nat} : b<p → (line X p).pivot=b → (line X p).minPt=a → Cell (line X p) a b (line X p).father →
      Routed X a b p
  | remote {a b x y u p : Nat} : Routed X x y u → u<a → a<b → b<p → Wire X (line X p) x y u a b →
      Routed X a b p

theorem twinned.back (f : Reads X C s) (g : twinned X s v) : twinned X C v :=
  Path.trans f g

theorem Header.edge (d : Header X x y) : Qedge X x y := by cases d <;> assumption
theorem Header.lt (d : Header X x y) : x<y := d.edge.lt
theorem Header.pos (d : Header X x y) : 0<y := Nat.lt_of_le_of_lt (Nat.zero_le _) d.lt
theorem Header.lift (d : Header X x y) (q : X <+: Y) : Header Y x y := by
  induction d with
  | first e u => exact .first (e.lift q) ((lineInitial q e.bound (by decide)).trans u)
  | next _ l e z m w ih =>
    have h := lineInitial q e.bound (by have:=e.lt;omega)
    exact .next ih l (e.lift q) (by rw [h];exact z) (by rw [h];exact m) (by rw [h];exact w)

theorem Header.small (d : Header X x y) (e : y<a) (p : Qedge X a b)
    (q : line X b=short2 x y z a b) : Header X a b :=
  .next d e p (by rw [q];rfl) (by rw [q];rfl) (by rw [q];exact ⟨0,Nat.lt_succ_self 1,rfl,rfl,rfl⟩)

theorem Header.sweep (d : Header X x y) (h : OK X C)
    (p : C.pivot=y) (l : x≤C.minPt)
    (mate : move X C x=C.father) : twinned X C C.father := by
  induction d generalizing C with
  | first w r =>
    obtain ⟨s,e⟩ := h.rewind (by omega)
    have q := e.pair (by rw [p,r];rfl)
    rw [p,r,show (two 0 1).minPt=0 by rfl,mate] at q
    unfold twinned
    rw [←q]
    exact e.reads
  | @next a b x y d f w r m g ih =>
    have u := w.lt
    have z := d.lt
    obtain ⟨s,e⟩ := h.rewind (by omega)
    have cc : Cell (line X C.pivot) a b x := by rw [p];exact g
    have a0 : a<C.minPt := by omega
    have b0 : b<C.minPt := by omega
    have k := e.forward cc a0 b0
    have t := e.father
    rw [p,w.father,mate] at t
    have sm : s.minPt=a := by
      rw [e.min]
      rw [p,m,move_low _ a0]
    have sp : s.pivot=b := by rw [e.pivot,p,r,move_low _ b0]
    apply twinned.back e.reads
    have fin := (ih e.out sp (Nat.le_of_eq sm.symm) ((e.out.active_point k).trans (mate.trans t.symm)))
    rwa [t] at fin

theorem Wire.lift (w : Wire X r x y p a b) (s : X <+: Y) (lo : 0<p) (hi : p≤X.length) :
    Wire Y r x y p a b :=
  ⟨w.min,w.pivot,w.start,w.second,by rw [lineInitial s hi lo];exact w.last⟩

theorem Routed.lt (d : Routed X a b p) : b<p := by cases d <;> assumption
theorem Routed.pos (d : Routed X a b p) : 0<p := Nat.lt_of_le_of_lt (Nat.zero_le _) d.lt

theorem Routed.lift (d : Routed X a b p) (s : X <+: Y) (hi : p≤X.length) : Routed Y a b p := by
  induction d with
  | localRow e f m w =>
    have h := lineInitial s hi (by omega)
    exact .localRow e (by rw [h];exact f) (by rw [h];exact m) (by rw [h];exact w)
  | @remote a b x y u p aux low ab h w ih =>
    have l := aux.pos
    have z : u<p := by omega
    exact .remote (ih (by omega)) low ab h
      (by rw [lineInitial s hi (by omega)];exact w.lift s l (by omega))

theorem Rewind.wire (d : Rewind X C s) (w : Wire X (line X C.pivot) x y p a b)
    (l : p<C.minPt) : Wire X s x y p (move X C a) (move X C b) := by
  have q := w.start.lt d.src.sh
  have t := w.start.le d.src.sh
  rw [w.pivot] at t
  refine ⟨by rw [d.min,w.min,move_low _ (show x<C.minPt by omega)],
    by rw [d.pivot,w.pivot,move_low _ l],d.forward w.start (by omega) (by omega),?_,?_⟩
  · obtain ⟨a,u⟩ := w.second
    have r := u.le d.src.sh
    rw [w.pivot] at r
    exact ⟨a,d.forward u (by omega) (by omega)⟩
  rw [d.father]
  exact d.forward w.last (Nat.lt_trans (w.last.lt d.src.sh) l) l

theorem Routed.sweep (d : Routed X a b p) (dest : Header X x y) (h : OK X C)
    (e : C.pivot=p) (lo : a≤C.minPt)
    (ma : move X C a=x) (mb : move X C b=y) (q : move X C (line X p).father=z) :
    twinned X C z := by
  induction d generalizing C with
  | @localRow a b p l v m c =>
    obtain ⟨s,f⟩ := h.rewind (by omega)
    have k : Cell (line X C.pivot) a b (line X p).father := by rw [e];exact c
    have t := f.cell k
    rw [ma,mb,q] at t
    have ps : s.pivot=y := by rw [f.pivot,e,v,mb]
    have ms : s.minPt=x := by rw [f.min,e,m,ma]
    have same : s.father=z := by rw [f.father,e,q]
    have u := dest.sweep f.out ps (Nat.le_of_eq ms.symm) ((f.out.active_point t).trans same.symm)
    rw [same] at u
    exact twinned.back f.reads u
  | @remote a b u v j p _ l _ lp w ih =>
    obtain ⟨s,f⟩ := h.rewind (by omega)
    have g := f.wire (x:=u) (y:=v) (p:=j) (a:=a) (b:=b) (by rw [e];exact w) (by omega)
    rw [ma,mb] at g
    have same : s.father=z := by rw [f.father,e,q]
    have z := ih f.out g.pivot (Nat.le_of_eq g.min.symm)
      (f.out.active_point g.start) (f.out.active_point g.second.choose_spec) ((f.out.active_point g.last).trans same)
    exact twinned.back f.reads z

theorem Routed.to_pair (d : Routed X a b p) (dest : Header X x y) (h : OK X C)
    (w : Wire X C a b p x y) : twinned X C C.father :=
  d.sweep dest h w.pivot (Nat.le_of_eq w.min.symm)
    (h.active_point w.start) (h.active_point w.second.choose_spec) (h.active_point w.last)

theorem Routed.triple (d : Routed X a b p) (start : Header X a b) (l : b<x)
    (w : (line X p).father=x) (h : OK X (three x p (X.length+1))) :
    twinned X (three x p (X.length+1)) p := by
  have e : move X (three x p (X.length+1)) x=p := by
    exact h.active_point (y:=p) ⟨0,Nat.lt_succ_self 1,rfl,rfl,rfl⟩
  exact d.sweep start h rfl (Nat.le_of_lt (Nat.lt_trans start.lt l))
    (move_low _ (Nat.lt_trans start.lt l)) (move_low _ l) (by rw [w];exact e)

#print axioms Routed.sweep
end IBLP.Shift
