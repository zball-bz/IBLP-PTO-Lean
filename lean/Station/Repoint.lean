import Station.Seek

/-! Re-expose a derived row at a longer physical prefix. The last
image can move. At slot zero only one earlier image in the target
station, its wall, must also be tracked. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m s i j t u v w k l n x y : ℕ} {f g F G : Fn} {B : Book}
  {X Y : Diagram} {r q : Line}

theorem Signal.other (d : Signal m B s u i v f G r) (p : Loose m B s u i v j f)
    (e : ∀ k, k<cell m j s → G k=F k) : Signal m B s u i v f F r :=
  ⟨d.big,d.min,d.cut,d.next,fun _ l h => by
    rw [←e _ (p.inc.cell_strict p.grade h)]
    exact d.pairs _ l h⟩

theorem Room.repoint (a : Room m B X v j) (t : OK X r)
    (p : (B v).row (cell m j s) = line X r.pivot) (o : 0<r.pivot)
    (l : (B v).atN (wall m j) ≤ r.minPt)
    (u0 : (B v).atN (wall m j-1)<(B v).atN (wall m j)) :
    Launcher m B s v j (Shift.move X r ∘ (B v).atN) X r := by
  have fixed {y} (h : y<wall m j) : (B v).atN y<r.minPt :=
    ((a.now.track.le (Nat.le_pred_of_lt h) le_rfl).trans_lt u0).trans_le l
  refine ⟨t,a,fun _ d => move_low _ (fixed d),?_⟩
  intro u i f d
  have b := d.signal
  rw [p] at b
  obtain ⟨q,e⟩ := t.rewind o
  have z := a.end_before d.wire.loose
  have h (x) (c : x≤cell m i (s+1)) : Shift.move X r ((B u).atN x)=(B u).atN x := by
    apply move_low
    rcases d.wire.levels.eq_or_lt with rfl|h
    · exact fixed (c.trans_lt (slot_lt (d.wire.progress rfl) (Nat.succ_le_succ (d.wire.horiz rfl).2.1)))
    have cp := (d.wire.vert h).2.center d.wire.grade
    exact (((a.old _ h).track.strict (c.trans_lt cp) le_rfl).trans_le (a.before _ _ h le_rfl)).trans_le
      (fixed (show 0<wall m j by have := wall_pos m j;omega)).le
  have z0 : Qedge X (Shift.move X r (line X r.pivot).pivot) (Shift.move X r (line X r.pivot).center) := by
    rw [b.cut,b.next,h (cell m i s) (Nat.le_succ _),h _ le_rfl]
    exact z.track.edge (cell m i s) (Nat.lt_succ_self _)
  obtain ⟨x,y⟩ := rewind_next e z0
  have l0 : beginAt m u i v ≤ cell m i (s+1) := by
    unfold beginAt;split;exact (wall_lt ..).le;omega
  refine ⟨q,.one e,by rw [y];exact b.big,by rw [e.min,b.min,h _ l0],
    by rw [e.pivot,b.cut,h (cell m i s) (Nat.le_succ _)],
    by rw [x,b.next,h _ le_rfl],?_⟩
  intro j l j'
  have r := e.cell (b.pairs j l j')
  rw [h j (by rw [cell_next];omega),h (j+1) (by rw [cell_next];omega)] at r
  exact r

theorem Trail.repoint (t : Trail m B X v n) (d : Edge m B s u i v j f)
    (l : cell m j s ≤ n) (h : Ends X y Y r)
    (p : r.pivot=(B v).atN (cell m j s)) (k : r.pivot < y)
    (e : (B v).atN (wall m j) ≤ r.minPt) :
    ∃ q, Ends X y Y q ∧ Signal m B s u i v f (Shift.move Y r ∘ (B v).atN) q := by
  rw [p] at k
  have g := wall_lt m j s
  have b := wall_pos m j
  have c := t.track.strict (by omega : wall m j-1<wall m j) (g.le.trans l)
  have p' := h.kept k
  have r0 := t.room (g.le.trans l) (p'.low (c.le.trans (t.track.le g.le l)))
  have pos := t.track.pos ((show 0<wall m j by omega).trans g) l
  have u0 := (t.final.path.row _ (by omega : 0<cell m j s) l).trans (p'.2.2 _ pos le_rfl)
  rw [←p] at u0
  obtain ⟨q,a,z⟩ := d.walk.seek (r0.repoint h.ok u0 (p.symm ▸ pos) e c)
  exact ⟨q,h.seek a,z⟩

theorem Trail.pair (h : Trail m B X v n) (l : i<j) (a : j≤n) :
    ∃ Y, Ends X ((B v).atN j) Y (two ((B v).atN i) ((B v).atN j)) := by
  have t := h.track.strict l a
  have e := Ends.init h.std (Nat.zero_lt_of_lt t) (h.support a)
  have q := h.track.edge (j-1) (by omega)
  rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt l)] at q
  have p := (h.track.between (show i≤j-1 by omega) ((Nat.sub_le j 1).trans a)).trim e.early
    ((e.kept q.lt).2.1)
  rw [←q.father] at p
  have z := e.seek (Seek.ancestor e.ok p)
  rw [e.index] at z
  exact ⟨_,z⟩

theorem Trail.displace (h : Trail m B X v n) (d : Edge m B s u i v j f)
    (l : cell m j s < y) (a : y≤n) :
    ∃ Y r, Ends X ((B v).atN y) Y r ∧ Signal m B s u i v f (B v).atN r := by
  obtain ⟨Y,e⟩ := h.pair l a
  have p := l.le.trans a
  obtain ⟨r,t,u⟩ := h.repoint d p e rfl (h.track.strict l a) (h.track.le (wall_lt ..).le p)
  exact ⟨_,r,t,u.other d.wire.loose (fun _ b => move_low _ (h.track.strict b p))⟩

#print axioms Trail.displace
end GapStudy.Station
