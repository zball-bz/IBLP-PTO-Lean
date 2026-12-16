import Station.Surface

/-! The last preserved part may end just at a wall. Its full
profile is inherited from a longer path. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {m s t c i j n u v w x y : ℕ} {B E : Book} {X Y : Diagram} {A : Page}

structure Rim (m : ℕ) (B : Book) (X : Diagram) (u n : ℕ) : Prop where
  earlier : ∀ v, v<u → Segment m B X v (B v).stop
  join : ∀ v, v<u → (B v).atN (B v).stop=(B (v+1)).atN 0
  closed : ∀ v, v<u → (B v).trim (B v).stop=B v
  data : Physical X (B u) n
  longer : ∃ k, n≤k ∧ Panel m B u k

theorem Trail.rim (p : Trail m B X u n) (e : i≤n) (d : SameRows X Y ((B u).atN i)) :
    Rim m B Y u i := by
  refine ⟨?_,p.join,p.closed,p.final.path.move (.refl ..) e d,n,e,p.final.profile⟩
  intro v l
  have h := p.before l
  exact h.move (.refl ..) h.profile.long le_rfl (d.low (p.below l le_rfl e))

theorem Rim.close (p : Rim m B X u n) (s : Path D X) (h : Front B E u n)
    (e : Segment m E X u i) : Trail m E X u i := by
  refine ⟨s,?_,?_,?_⟩
  · intro v l
    rcases l.eq_or_lt with rfl|l
    · rw [endAt,if_pos rfl];exact e
    rw [endAt,if_neg l.ne,←h.old _ l]
    have d := p.earlier _ l
    exact d.move (h.back l _) d.profile.long le_rfl (.refl d.path.limit)
  · intro v l
    rw [←h.old _ l,p.join _ l]
    rcases Nat.eq_or_lt_of_le (show v+1≤u from l) with e'|e'
    · rw [e'];exact h.addr _ (Nat.zero_le _)
    rw [h.old _ e']
  intro v l
  rw [←h.old _ l]
  exact p.closed _ l

theorem Panel.home_on (p : Panel m B u n) (h : Front B E u (wall m i+s)) (z : 0 < i)
    (e : u=0) : Home m (E u) := by
  have r (x) (l : x<wall m 1) : x ≤ wall m i+s := (l.le.trans
    (wall_mono z)).trans (Nat.le_add_right _ _)
  have a := p.home e
  refine ⟨fun x l => (h.addr x (r _ (by rw [wall_one];omega))).symm.trans (a.initial _ l),
    (h.row _ (r _ (by rw [wall_one];omega))).symm.trans a.small,
    (h.row _ (r _ (by rw [wall_one];omega))).symm.trans a.long,?_,?_⟩
  · intro l
    rw [←h.row 5 (r _ (by rw [wall_one];omega)),a.second l]
  intro l
  have t := r _ (slot_lt (show 0<1 by decide) (Nat.le_succ m))
  change top m 0 ≤ _ at t
  rw [←h.row _ t,←h.addr _ t,←h.addr _ ((cell_mono le_rfl (Nat.sub_le m 1)).trans t),a.more l]

/-- All slots strictly before the seam keep their profile. -/
theorem Rim.append (p : Rim m B X u (wall m i+s)) (std : Path D X)
    (e : Front B E u (wall m i+s)) (l : 0 < i) (_a : s≤m+1) (q : top m 1 ≤ n)
    (data : Physical X (E u) n)
    (ord : ∀ j t, t≤m → cell m i s ≤ cell m j t → cell m j t ≤ n → Normal m E u j t)
    (last : ∀ j, i≤j → peak m j ≤ n → Last m E u j n) :
    Trail m E X u n := by
  obtain ⟨k,r,h⟩ := p.longer
  apply p.close std e
  refine ⟨⟨q,h.home_on e l,fun t => (h.later t).move e ((wall_pos _ _).trans (Nat.le_add_right _ _)),?_,?_⟩,data⟩
  · intro j t b d v
    rcases lt_or_ge (wall m i+s) (cell m j t) with y|y
    · exact ord _ _ b (by unfold cell at *;omega) d
    obtain ⟨u',j',f,t'⟩ := h.ordinary _ _ b (y.trans r) v
    exact ⟨_,_,_,t'.move (e.low y)⟩
  intro j d
  rcases lt_or_ge j i with b|b
  · have z := wall_mono (m:=m) (show j+1 ≤ i from b)
    have u := z.trans (Nat.le_add_right _ s)
    have t := (early (m:=m) b).le.trans (Nat.le_add_right _ s)
    rcases h.last j (t.trans r) with l|⟨v,j',f,t',ac,w⟩
    · exact .inl ⟨by rw [←e.row _ t]; exact l.1,fun _ => by
        rw [←e.row _ u];exact l.2 (u.trans r)⟩
    refine .inr ⟨v,j',f,t'.move (e.low t),ac.move (e.low ((Nat.le_succ (top m j)).trans t)),?_⟩
    intro _
    rw [←e.row _ u,←e.old _ (t'.wire.terminal rfl)]
    exact w (u.trans r)
  exact last _ b d

end GapStudy.Station
