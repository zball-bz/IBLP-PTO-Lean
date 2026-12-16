import ReplayBlock.Terminal

/-! A vertical last row determines its source and its entire
station map. Thus the strengthened last-row condition applies to
any derivation using that row, independently of how it was chosen. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {m u v w i j r s t x y z n l : ℕ} {D : Layout m} {B : Book} {f g : Fn}
  {X : Diagram}

theorem Trail.old_id (h : Trail m B X v n)
    (a : u<v) (b : w<v) (l : i<(B u).stop) (t : j<(B w).stop)
    (e : (B u).atN i=(B w).atN j) : u=w ∧ i=j := by
  rcases lt_trichotomy u w with p|rfl|p
  · exact False.elim ((((h.drop b.le).old_lt p l).trans_le
      ((h.before b).path.track.le (Nat.zero_le _) t.le)).ne e)
  · exact ⟨rfl,(h.before a).path.track.equal l.le t.le e⟩
  exact False.elim ((((h.drop a.le).old_lt p t).trans_le
    ((h.before a).path.track.le (Nat.zero_le _) l.le)).ne e.symm)

theorem Trail.unique (h : Trail m B X v n) (a : Direct m B (m+1) u i v j f)
    (b : Direct m B (m+1) w r v j g) (l : peak m j ≤ n) :
    u=w ∧ i=r ∧ Agree i f g := by
  have y := a.wire.terminal rfl
  have z := b.wire.terminal rfl
  obtain ⟨rfl,c⟩ := h.old_id y z (a.wire.limit y) (b.wire.limit z)
    (a.signal.cut.symm.trans b.signal.cut)
  have t : i=r := (top_strict m).injective (Nat.succ.inj c)
  subst r
  refine ⟨rfl,rfl,?_⟩
  have pos : 0<cell m j (m+1) := (by decide : 0<2).trans (cell_pos ..)
  have sh : Shape ((B v).row (cell m j (m+1))) ((B v).atN (cell m j (m+1))) := by
    rw [h.final.path.row _ pos l]
    exact (sound030.ofPath h.std).rows _ (h.track.pos pos l) (h.support l)
  intro x e
  have d := (wall_mono (m:=m) e).trans_lt (wall_lt m i (m+1))
  have p := ((a.up y).cell _ d).mate sh
  have q := ((b.up z).cell _ d).mate sh
  have e' := p.symm.trans q
  rw [Function.comp_apply,Function.comp_apply,span_wall,span_wall] at e'
  exact (wall_strict m).injective (h.track.equal
    ((wall_mono (a.wire.inc.room e)).trans ((wall_lt ..).le.trans l))
    ((wall_mono (b.wire.inc.room e)).trans ((wall_lt ..).le.trans l)) e')

theorem Higher.simultaneous (h : Higher D B v) (a : Direct m B (m+1) u i v j f)
    (l : peak m j ≤ (B v).stop) : Through m B m u i v j f := by
  rcases h.here.path.final.profile.last _ l with e|⟨w,r,g,b,c,_⟩
  · have t := h.amount a (a.wire.terminal rfl) l
    have p : 2<cell m i (m+1) := cell_pos ..
    exact False.elim ((t.symm.trans_le e.1).not_gt (Nat.lt_succ_of_lt p))
  obtain ⟨rfl,rfl,t⟩ := h.here.path.unique a b l
  exact c.change t.symm

#print axioms Higher.simultaneous
end GapStudy.Station
