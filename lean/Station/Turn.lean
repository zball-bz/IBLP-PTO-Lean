import Station.Home

/-! The additional read when a positive ordinary grade is available.
Its pivot is the ordinary zero slot and it sends the wall to the row
immediately preceding the top ordinary slot. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m s i j t u v w k l n x y : ℕ} {f g F G : Fn} {B : Book}
  {X Y : Diagram} {r q : Line}

def turn (m j : ℕ) := wall m j + m
theorem turn_succ (m j : ℕ) : turn m j+1=top m j := by unfold turn top cell;omega
theorem turn_pos (m j : ℕ) : 2≤turn m j := (wall_pos _ _).trans (Nat.le_add_right ..)
theorem turn_eq (j : ℕ) (p : 0<m) :
    cell m j (m-1) = turn m j := by unfold turn cell;omega

theorem Trail.single_turn (h : Trail m B X v n) (a : Across m B m v 0 j)
    (p : top m j ≤ n) (l : 0<m) :
    ∃ Y q, Ends X ((B v).atN (top m j)) Y q ∧
      q.pivot = (B v).atN (cell m j 0) ∧ q.minPt=(B v).atN (wall m j) ∧
      Shift.move Y q ((B v).atN (wall m j)) = (B v).atN (turn m j) := by
  obtain ⟨Y,r,f,c,b,d⟩ := h.home_expose le_rfl p a
  have z := h.lowRoom (a.wire.progress rfl) p
  have w : (B 0).atN (top m 0)<(B v).atN (top m j) :=
    z.trans_le (h.track.le (cell_mono le_rfl (Nat.zero_le m)) p)
  have idx := h.initial_size
  have e := (h.all 0 (Nat.zero_le v)).path
  have o : 0<top m 0 := by rw [top_zero];omega
  have t := e.track.pos o ((top_mono (Nat.zero_le _)).trans idx)
  have d0 : r.pivot=(B 0).atN (top m 0) := d.cut
  obtain ⟨q,k⟩ := b.ok.rewind (d0.symm ▸ t)
  have u : line Y r.pivot=(B 0).row (top m 0) := by
    rw [d0,← (b.kept w).2.2 _ t le_rfl,e.row _ o ((top_mono (Nat.zero_le _)).trans idx)]
  obtain ⟨z0,z1,z2⟩ := h.firstHome.source l
  rw [←u] at z0 z1 z2
  have m0 : Shift.move Y r 2=(B v).atN (wall m j) := by
    have e := d.send_wall b.ok (Nat.le_succ m) (by omega : 0<1+m)
    rw [wall_zero,Nat.add_zero,Nat.add_zero,h.liftBase 2 (by decide),c] at e
    exact e
  have m1 : Shift.move Y r 3=(B v).atN (cell m j 0) := by
    have e := d.send_wall b.ok (Nat.le_succ m) (by omega : 1<1+m)
    rw [wall_zero,h.liftBase 3 (by decide),c] at e
    exact e
  have m2 : Shift.move Y r ((B 0).atN (cell m 0 (m-1)))=(B v).atN (turn m j) := by
    rw [turn_eq _ l]
    have e := d.send_wall b.ok (Nat.le_succ m) (by omega : m<1+m)
    rw [c] at e
    exact e
  have d' := k.cell z2
  rw [m0,m1,m2] at d'
  exact ⟨_,q,b.step k,by rw [k.pivot,z1,m1],by rw [k.min,z0,m0],k.out.active_point d'⟩

structure Turned (m : ℕ) (B : Book) (v j : ℕ) (Y : Diagram) (r : Line) : Prop where
  cut : r.pivot=3
  low : Shift.move Y r 0=(B v).atN 0
  header : Shift.move Y r 1=(B v).atN 1
  base : Shift.move Y r 2=(B v).atN (turn m j)

theorem Trail.finish (h : Trail m B X v n)
    (t : Ends X y Y r) (e : f 0=j) (b : Signal m B 0 0 0 v f G r)
    (d : ∀ k, k<2 → G k=(B v).atN k)
    (k : G (wall m j)=(B v).atN (turn m j)) :
    Turned m B v j Y r := by
  have u (x) (l : x<2) : Shift.move Y r x=(B v).atN x := by
    by_cases z : 0=v
    · subst v
      rw [move_low,h.liftBase x (by omega)]
      rw [b.min,beginAt,if_pos rfl,wall_zero,h.liftBase 2 (by decide)]
      exact l
    have p := b.send t.ok (x:=x) (by rw [beginAt,if_neg z];omega)
      (by rw [cell,wall_zero];omega)
    rwa [h.liftBase x (by omega),span_lo _ _ l,d _ l] at p
  refine ⟨by rw [b.cut,cell,wall_zero];exact h.liftBase 3 (by decide),u 0 (by decide),u 1 (by decide),?_⟩
  have y := b.send_wall t.ok (Nat.zero_le _) (by decide : 0<1+0)
  rwa [e,wall_zero,Nat.add_zero,Nat.add_zero,h.liftBase 2 (by decide),k] at y

theorem Trail.turn (h : Trail m B X v n) (a : Across m B m v 0 j)
    (p : top m j ≤ n) :
    ∃ Y r, Ends X ((B v).atN (top m j)) Y r ∧ Turned m B v j Y r := by
  rcases Nat.eq_zero_or_pos m with rfl|l
  · obtain ⟨Y,r,f,c,b,d⟩ := h.home_expose le_rfl p a
    exact ⟨_,r,b,h.finish b c d (fun _ _ => rfl) rfl⟩
  obtain ⟨Y,q,e,t,z,k⟩ := h.single_turn a p l
  obtain ⟨f,d⟩ := (a 0 (Nat.zero_le _)).walk.aux h (Nat.zero_le _)
  have i : cell m j 0 < top m j := by unfold top cell;omega
  have j0 := h.track.strict i p
  have u := wall_lt m j 0
  have r : Room m B Y v j :=
    h.room (u.le.trans (i.le.trans p)) (e.kept (h.track.strict
      ((Nat.sub_le _ 1).trans_lt (u.trans i)) p))
  have k' := h.track.strict (by have := wall_pos m j;omega : wall m j-1<wall m j)
    (u.le.trans (i.le.trans p))
  have p0 := h.track.pos (by omega : 0<cell m j 0) (i.le.trans p)
  have orig := (h.final.path.row _ (by omega : 0<cell m j 0) (i.le.trans p)).trans
    ((e.kept j0).2.2 _ p0 le_rfl)
  rw [←t] at orig
  have seed := r.repoint e.ok orig (by rwa [t]) z.ge k'
  obtain ⟨r,g,m⟩ := d.seek seed
  exact ⟨_,r,e.seek g,h.finish (e.seek g) d.loose.inc.last m
    (fun _ l => seed.old _ (l.trans_le (wall_pos _ _))) k⟩

#print axioms Trail.turn
end GapStudy.Station
