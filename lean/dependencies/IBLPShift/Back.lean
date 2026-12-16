import IBLPShift.Headers

/-! Concatenable, executable backward jumps. Mid-level indices range over
the frozen prefix X. The current work row always has index X.length+1. -/
namespace IBLP.Shift
open WF030

variable {X : Diagram} {C r s : Line} {a b c u v p x y z n : Nat}

def Back (X : Diagram) (a b : Nat) :=
  OK X (two b (X.length+1)) → twinned X (two b (X.length+1)) a

theorem Back.same (X : Diagram) (a : Nat) : Back X a a := fun _ => Path.here _

theorem twinned.step (h : twinned X C b) (s : OK X C) (l : Back X a b) : twinned X C a :=
  twinned.back h (l (s.read h))

theorem Back.trans (u : Back X a b) (v : Back X b c) : Back X a c :=
  fun s => (v s).step s u

theorem triple_cell (a b n : Nat) : Cell (three a b n) a b b :=
  ⟨0,Nat.lt_succ_self 1,rfl,rfl,rfl⟩

theorem Header.triple (d : Header X x y) (h : OK X (three x y (X.length+1))) :
    twinned X (three x y (X.length+1)) y :=
  d.sweep h rfl (Nat.le_refl _) (h.active_point (triple_cell _ _ _))

theorem Rewind.as_pair (d : Rewind X (two v (X.length+1)) s)
    (e : line X v=three a b v) :
    s=three a b (X.length+1) := by
  have g : Shape (three a b v) v := by
    have h := d.src.sh
    change Shape (line X v) v at h
    rw [e] at h;exact h
  have l : a<v := g.beforeEnd (j:=0) (by simp)
  have q : b<v := g.left
  have f := d.triple (by change (line X v).count=2;rw [e];rfl)
    (by change (line X v).period=1;rw [e])
  change s=three (move X _ (line X v).minPt) (move X _ (line X v).father) _ at f
  rw [e] at f
  exact f.trans (by
    change three (move X _ a) (move X _ b) _=_
    rw [move_pair _ _ _ l,move_pair _ _ _ q])

theorem triple_back (d : OK X C) (g : twinned X C v) (p : 0<v)
    (e : line X v=three a b v) : Reads X C (three a b (X.length+1)) := by
  obtain ⟨s,l,t⟩ := d.copy_from p g
  rwa [t.as_pair e] at l

theorem Header.back (u : Header X x y) : Back X x y := by
  intro h
  cases u with
  | first e l =>
    obtain ⟨s,d⟩ := h.rewind (Nat.lt_succ_self 0)
    have u := d.pair (by change (line X 1).count=1;rw [l];rfl)
    change s=two (move X (two 1 (X.length+1)) (line X 1).minPt) _ at u
    rw [l,show (two 0 1).minPt=0 by rfl,move_pair _ _ _ (Nat.zero_lt_succ _)] at u
    subst s; exact d.reads
  | @next a b x y p j e w m c =>
    obtain ⟨s,d⟩ := h.rewind (Nat.lt_of_le_of_lt (Nat.zero_le x) e.lt)
    have z := p.lt
    have l := e.lt
    have t := d.cell (x:=a) (y:=b) (z:=x) c
    rw [move_pair X y _ (by omega),move_pair X y _ (by omega),move_pair X y _ l] at t
    have q := d.pivot
    have r := d.min
    change _=move X _ (line X y).pivot at q
    change _=move X _ (line X y).minPt at r
    rw [w,move_pair _ y _ (by omega)] at q
    rw [m,move_pair _ y _ (by omega)] at r
    have f := d.father
    change _=move X _ (line X y).father at f
    rw [e.father,move_pair _ _ _ l] at f
    have v := p.sweep d.out q (Nat.le_of_eq r.symm) ((d.out.active_point t).trans f.symm)
    rw [f] at v
    exact twinned.back d.reads v

theorem Routed.back (q : Routed X a b p) (h : Header X a b) : Back X (line X p).father p := by
  intro t
  have w := (t.origin q.pos).sh
  change Shape (line X p) p at w
  have l := h.lt
  have hi := q.lt
  have small : a<p := by omega
  have v := q.sweep h t rfl (Nat.le_of_lt small) (move_pair _ _ _ small) (move_pair _ _ _ hi)
    (move_pair _ _ _ w.left)
  exact v

theorem Routed.back_at (q : Routed X a b p) (h : Header X a b)
    (g : Qedge X u p) : Back X u p := g.father ▸ q.back h

theorem Routed.short (l : b<p) (e : line X p=short2 a b z x p) : Routed X a b p := by
  refine .localRow l (by rw [e];rfl) (by rw [e];rfl) ?_
  rw [e];exact ⟨0,Nat.lt_succ_self 1,rfl,rfl,rfl⟩

theorem Routed.medium (l : b<p) (e : line X p=quad a b x p) : Routed X a b p := by
  refine .localRow l (by rw [e];rfl) (by rw [e];rfl) ?_
  rw [e];exact ⟨0,Nat.lt_succ_self 1,rfl,rfl,rfl⟩

theorem Routed.three_back (d : Routed X a b p) (h : Header X a b) (j : b<x)
    (e : Qedge X x p) (l : p<v) (r : line X v=three x p v) : Back X p v := by
  intro t
  have a := triple_back t (Path.here _) (by omega) r
  exact twinned.back a (d.triple h j e.father (t.read a))

theorem Header.three_back (d : Header X a b) (l : b<v) (r : line X v=three a b v) :
    Back X b v := by
  intro t
  have a := triple_back t (Path.here _) (by omega) r
  exact twinned.back a (d.triple (t.read a))

end IBLP.Shift
