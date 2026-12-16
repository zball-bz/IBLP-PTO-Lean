import ReplayBlock.Launch

/-! Actual returns along an arbitrary declared arrow, including
a return at an earlier marker via a two-entry row. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock Refutation Refutation.Lineage
variable {m s t u v i j x y n : ℕ} {p w : Position m}
  {Y : Diagram} {r : Line} {f g : Fn} {o : Mark m}

theorem called (h : Host w o p) (d : Move o (key m w.B w.u j)) (l : Arc s d)
    (goal : j=w.c 0 ∨ s=0 ∧ j<w.c 0) : (Position.geo m).Back s p w d := by
  have t := w.path
  have a : j≤w.c 0 := goal.elim Eq.le (fun e => e.2.le)
  have b := cell_mono (m:=m) (a.trans (w.rack.le (Nat.zero_le _) le_rfl)) l.grade
  have c : s=0 ∨ w.c 0≤j := goal.elim (fun e => .inr e.ge) (fun e => .inl e.1)
  have q := Mark.available l.prev
  obtain ⟨f,k,old,here⟩ := l.unpack
  have launch : ∃ n Y r, Ends w.X n Y r ∧ w.first≤n ∧
      (w.B w.u).atN (cell m j s) ≤ n ∧ Signal m w.B s o.level o.column w.u f (w.B w.u).atN r := by
    rcases goal with rfl|⟨rfl,g⟩
    · obtain ⟨Y,r,e,z⟩ := t.expose (k _ le_rfl) b
      exact ⟨_,Y,r,e,t.track.le (cell_mono le_rfl (Nat.zero_le _)) b,le_rfl,z⟩
    have y : cell m j 0<cell m (w.c 0) 0 := increasing_cells g (Nat.zero_le _)
    obtain ⟨Y,r,e,z⟩ := t.displace (k _ le_rfl) y w.start
    exact ⟨_,Y,r,e,le_rfl,(t.track.strict y w.start).le,z⟩
  obtain ⟨n,Y,r,e,g,y,z⟩ := launch
  let i := k.start q l.grade b c
  have v := k.wire.warp_agree q
  have u := i.physical e g y (k.wire.agree v) (z.change v k.wire.grade)
  have p0 : o=(i.layout Y r).src := coordinates l.prev
  refine u.back (by rwa [←p0]) d p0 i.tgt.symm rfl (fun _ e => l.sub_link e) ?_
  intro z r0
  rw [i.behind]
  rcases prev_or.mp r0 with l|l
  · rw [if_pos l.1,old _ l]
  rw [if_neg (not_lt_of_ge l.1.ge),here _ l]
  exact congrArg _ (v _ l.2.2.1.le)

theorem repeated (h : Host w o p) (d : Move o (key m w.B w.u j))
    (e : o=key m w.B w.u j) (f : Unmoved d) (a : 0<j) (b : j<w.c 0) :
    (Position.geo m).Back 0 p w d := by
  obtain ⟨Y,r,z⟩ := identity_trigger a b
  subst o
  have i := identity_start a b
  refine z.back h d i.src.symm i.tgt.symm rfl (fun _ e => f.link e) ?_
  intro t l
  rw [f _ l,i.behind]
  rcases prev_or.mp l with q|q
  · rw [if_pos (prev_key.mp q).1]
  rw [if_neg (not_lt_of_ge (same_key.mp q).1.ge)]
  exact (same_key.mp q).2.2.2

theorem Position.restore (m) : (Position.geo m).Restore := by
  intro p w h s o t d l
  exact called ⟨h,t⟩ d l (.inl rfl)

theorem Position.retreat (m) : (Position.geo m).Retreat := by
  intro p w h o y t a d l
  change Position m at p w
  have b : Host w o p := ⟨h,t.imp_right fun u => ⟨true,u⟩⟩
  obtain ⟨_,e,r,g⟩ := same_key.mp (show Mark.same y w.loc from a)
  generalize y.column=j at e r g
  subst y
  rcases l with ⟨q,f⟩|⟨_,v⟩
  · exact repeated b d q f e r
  exact called b d (v.lower (Nat.zero_le _)) (.inr ⟨rfl,r⟩)

#print axioms Position.restore
#print axioms Position.retreat
end GapStudy.Station
