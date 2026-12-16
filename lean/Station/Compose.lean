import Station.Arc

namespace GapStudy.Station
open IBLP GapStudy.Refutation Refutation.Lineage
variable {m i j k n s t u v w x y z : ℕ} {f g h : Fn} {B E : Book}
  {a b c : Mark m}

namespace Mark
theorem present (e : (lineages m).Prev a b) : a = key m b.book a.level a.column := by
  rcases prev_or.mp e with p|p
  · exact p.2.2.2
  have q := p.2.2.2
  rwa [←p.1] at q

theorem available (e : (lineages m).Prev a b) : 0<a.column := by
  rcases prev_or.mp e with p|p <;> exact p.2.1

theorem from_here (e : same a b) (l : i<a.column) (h : 0 < i) :
    same (key m b.book b.level i) a := by
  refine ⟨e.1.symm,h,l,?_⟩
  have t : a.book = b.book.limit b.level (top m a.column) := congrArg Mark.book e.2.2.2
  rw [t,e.1]
  exact (key_restrict _ l.le _ _).symm

theorem near (a : Mark m) (l : i<a.column) (h : 0 < i) :
    same (key m a.book a.level i) a := ⟨rfl,h,l,rfl⟩

theorem old_at (d : a.level<u) (l : peak m a.column < (B a.level).stop)
    (e : 0<a.column) (h : a = key m B a.level a.column) :
    prev a (key m B u i) := prev_key.mpr ⟨d,e,l,h⟩
end Mark

namespace Arc
variable {d : Move a b} {e : Move b c}

theorem via (h : Arc s d) (l : (lineages m).Prev b c) :
    ∃ f, Through m c.book s a.level a.column b.level b.column f ∧ Follows d f := by
  obtain ⟨f,t,n⟩ := h.proof
  have u : Front b.book c.book b.level (top m b.column) := by
    have p := congrArg Mark.book (Mark.present l)
    change b.book = c.book.limit b.level (top m b.column) at p
    have j := (Front.taken c.book b.level (top m b.column)).symm
    exact Eq.mpr (congrArg (fun r => Front r c.book b.level (top m b.column)) p) j
  exact ⟨f,t.move (u.low (cell_mono le_rfl h.grade)),n⟩

theorem comp (p : Arc s d) (q : Arc t e) (l : s≤t) : Arc s (d.thenDo e) := by
  obtain ⟨f,v,g⟩ := p.via q.prev
  obtain ⟨k,bw,h⟩ := q.proof
  refine ⟨p.grade,p.prev.trans q.prev,_,v.comp (bw.low l) (Mark.available p.prev),?_,?_⟩
  · intro z t
    have m : Mark.prev z b := by
      rcases prev_or.mp p.prev with v|v
      · exact Mark.prev_prev t v
      exact Mark.prev_same t v
    exact (congrArg e.act (g.old _ t)).trans (h.old _ m)
  intro z t
  have r := Mark.near b (v.wire.lower t.2.2.1)
    ((v.wire.first (Mark.available p.prev)).symm.trans_lt
      (v.wire.inc.lt t.2.1 t.2.2.1.le))
  exact (congrArg e.act (g.here _ t)).trans (h.here _ r)

theorem restrict (p : Arc s d) (v : Mark.prev a b) (l : Mark.same c a) :
    Mark.prev c (d.act c) ∧ Arc m (d.sub (show (lineages m).Prev c a from ⟨true,l⟩)) := by
  obtain ⟨f,w,h⟩ := p.proof
  have u := w.front v.1 l.2.2.1
  have j : c = key m b.book a.level c.column := by
    have t := (Mark.same_prev l v).2.2.2
    rwa [l.1] at t
  have b0 := h.here _ l
  have src : Mark.prev c (d.act c) := by
    rw [b0,prev_key]
    exact ⟨l.1.trans_lt v.1,l.2.1,by rw [l.1];exact (u.wire.limit v.1),by rw [l.1];exact j⟩
  refine ⟨src,le_rfl,⟨false,src⟩,f,?_,?_,?_⟩
  · rw [b0,l.1]
    apply (u.low (Nat.le_succ m)).move
    exact Front.taken _ _ _
  · exact fun _ t => h.old _ (Mark.prev_same t l)
  intro z t
  change d.act z = _
  rw [h.here _ (Mark.same_same t l),b0]
  exact (key_restrict _ (w.wire.inc.le t.2.2.1.le l.2.2.1.le) _ _).symm

theorem change_segment (p : Arc s d) (q : Arc t e) (l : s≤t)
    (k : Mark.same a b) : Arc s (inc (T:=lineages m) (e.prior (i:=true) k)) := by
  obtain ⟨f,v,h⟩ := p.via q.prev
  obtain ⟨g,w,r⟩ := q.proof
  have src := r.here _ k
  have pre : Mark.same (e.act a) c := e.prior (i:=true) k
  have a' : Through m c.book s (e.act a).level (e.act a).column c.level c.column
      (jump (e.act a).column c.column) := by
    rcases prev_or.mp q.prev with u|u
    · rw [src,key_level,key_col]
      rw [k.1] at v
      exact v.transfer (w.low l) u.1
    have eq := q.same u a ⟨true,k⟩
    change e.act a = a at eq
    rw [eq]
    have d := v.comp (w.low l) k.2.1
    have t := k.1.trans u.1
    exact d.change (d.wire.jump_eq t)
  refine ⟨p.grade,⟨true,pre⟩,_,a',fun _ _ => rfl,?_⟩
  intro z t
  rw [jump_old _ t.2.2.1]
  exact (Mark.same_same t pre).2.2.2

#print axioms restrict
#print axioms change_segment
end Arc
end GapStudy.Station
