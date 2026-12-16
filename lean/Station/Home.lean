import Station.Repoint

namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m s i j t u v w k l n x y : ℕ} {f g F G : Fn} {B : Book}
  {X Y : Diagram} {A : Page} {r q : Line}

theorem Trail.zero (h : Trail m B X u n) (l : v≤u) (d : s≤m) :
    ∀ j, (0<j) → j≤v → ∃ k f, k<j ∧ Direct m B s k 0 j 0 f := by
  intro j a y
  have p := (h.all j (y.trans l)).profile
  obtain ⟨k,i,f,e⟩ := p.ordinary 0 s d
    ((cell_mono (Nat.zero_le _) d).trans p.long) (.inl a)
  have b : k<j := lt_of_le_of_ne e.wire.levels (fun t => Nat.not_lt_zero _ (e.wire.progress t))
  have z : i=0 := Nat.eq_zero_of_le_zero e.wire.inc.size
  subst i
  exact ⟨k,f,b,e⟩

theorem Walk.aux (r : Walk m B s v 0 u j f) (h : Trail m B X u n) (a : s≤m) :
    ∃ g, Walk m B s 0 0 u j g := by
  induction v using Nat.strong_induction_on generalizing f with
  | h v ih =>
    rcases Nat.eq_zero_or_pos v with rfl|p
    · exact ⟨f,r⟩
    obtain ⟨k,z,t,c⟩ := h.zero r.loose.levels a v p le_rfl
    exact ih k t (r.read c (.inr t))

theorem Home.source (d : Home m A) (z : 0<m) :
    let r := A.row (top m 0)
    r.minPt=2 ∧ r.pivot=3 ∧ Cell r 2 3 (A.atN (cell m 0 (m-1))) := by
  dsimp only
  match m with
  | 0 => omega
  | 1 =>
    change (A.row 4).minPt=2 ∧ (A.row 4).pivot=3 ∧ Cell (A.row 4) 2 3 (A.atN 3)
    rw [d.long,d.initial 3 (by decide)]
    exact ⟨rfl,rfl,triple_cell 2 3 4⟩
  | 2 =>
    change (A.row 5).minPt=2 ∧ (A.row 5).pivot=3 ∧ Cell (A.row 5) 2 3 (A.atN 4)
    rw [d.second (by decide),d.initial 4 (by decide)]
    exact ⟨rfl,rfl,0,by decide,rfl,rfl,rfl⟩
  | n+3 =>
    rw [d.more (by omega)]
    exact ⟨rfl,rfl,0,by simp [Line.count,TR.start],rfl,rfl,rfl⟩

theorem Trail.initial_size (h : Trail m B X v n) : top m 1 ≤ endAt B v n 0 :=
  (h.all _ (Nat.zero_le _)).profile.long

theorem Trail.firstHome (h : Trail m B X v n) : Home m (B 0) :=
  (h.all _ (Nat.zero_le _)).profile.home rfl

theorem Trail.liftBase (h : Trail m B X v n) (x : ℕ) (p : x≤4) :
    (B 0).atN x=x := h.firstHome.initial _ p

theorem Trail.lowRoom (h : Trail m B X v n) (p : 0<j) (l : top m j≤n) :
    (B 0).atN (top m 0)<(B v).atN (cell m j 0) := by
  rcases Nat.eq_zero_or_pos v with rfl|t
  · exact h.track.strict ((slot_lt p (Nat.le_succ _)).trans (wall_lt ..))
      ((cell_mono le_rfl (Nat.zero_le _)).trans l)
  exact h.meet t ((top_mono (Nat.zero_le _)).trans (h.before t).profile.long)
    ((cell_mono le_rfl (Nat.zero_le _)).trans l) (by have := cell_pos m j 0;omega)

theorem Trail.signal_zero (h : Trail m B X v n) (p : s≤m)
    (ok : Launcher m B s v j G Y r) (a : Across m B m v 0 j) :
    ∃ f q, f 0=j ∧ Seek Y r q ∧ Signal m B s 0 0 v f G q := by
  obtain ⟨g,d⟩ := (a _ p).walk.aux h p
  obtain ⟨q,t,e⟩ := d.seek ok
  exact ⟨g,q,d.loose.inc.last,t,e⟩

theorem Trail.home_expose (h : Trail m B X v n) (p : s≤m) (l : cell m j s≤n)
    (a : Across m B m v 0 j) :
    ∃ Y q f, f 0=j ∧ Ends X ((B v).atN (cell m j s)) Y q ∧ Signal m B s 0 0 v f (B v).atN q := by
  obtain ⟨g,d⟩ := (a _ p).walk.aux h p
  have z := wall_lt m j s
  have t : 0<cell m j s := by omega
  have b := Ends.init h.std (h.track.pos t l) (h.support l)
  rw [←h.final.path.row _ t l] at b
  have w := h.track.strict ((Nat.sub_le _ 1).trans_lt z) l
  obtain ⟨r,c,q⟩ := d.seek (Launcher.begin b.ok (h.room (z.le.trans l) (b.kept w)))
  exact ⟨_,r,_,d.loose.inc.last,b.seek c,q⟩

end GapStudy.Station
