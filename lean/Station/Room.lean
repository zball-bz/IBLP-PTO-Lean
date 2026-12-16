import Station.Signal

/-! Data strictly before the receiving station. Its wall may
be retargeted, as needed by the segment change. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m s i j t u v w k l n x y : ℕ} {f g F G : Fn} {B : Book}
  {X Y : Diagram} {r q : Line}

structure Room (m : ℕ) (B : Book) (X : Diagram) (u i : ℕ) : Prop where
  now : Physical X (B u) (wall m i-1)
  old : ∀ v, v<u → Physical X (B v) (B v).stop
  before : ∀ s t, s<t → t≤u → (B s).atN (B s).stop ≤ (B t).atN 0

theorem Trail.room (a : Trail m B X u n) (l : wall m i≤n)
    (r : SameRows X Y ((B u).atN (wall m i-1))) : Room m B Y u i := by
  refine ⟨a.final.path.move (.refl _ _ _) ((Nat.sub_le _ _).trans l) r,?_,?_⟩
  · intro v t
    exact (a.before t).path.move (.refl _ _ _) le_rfl
      (r.low (a.below t le_rfl ((Nat.sub_le _ _).trans l)))
  intro s t h p
  exact (a.drop p).old_le h

namespace Room
variable (a : Room m B X w k)
include a

theorem covered (b : u≤w) (x : u<w → n≤(B u).stop) (r : u=w → n<wall m k) :
    Physical X (B u) n := by
  rcases b.eq_or_lt with rfl|e
  · exact a.now.move (.refl _ _ _) (Nat.le_pred_of_lt (r rfl))
      (.refl (a.now.le (Nat.le_pred_of_lt (r rfl))))
  exact (a.old _ e).move (.refl _ _ _) (x e) (.refl ((a.old _ e).le (x e)))

theorem end_before (p : Loose m B s v j w k g) :
    Physical X (B v) (cell m j (s+1)) := by
  apply a.covered p.levels
  · exact fun e => ((p.vert e).center p.grade).le
  exact fun e => slot_lt (p.progress e) (Nat.succ_le_succ (p.horiz e).2.1)

theorem original (p : Loose m B s v j w k g) :
    (B v).row (cell m j s) = line X ((B v).atN (cell m j s)) :=
  (a.end_before p).row _ (Nat.lt_trans (by decide) (cell_pos ..)) (Nat.le_succ _)

theorem crossing (p : Loose m B s v j w k g) (d : Signal m B s v j w g G r)
    (l : Direct m B s u i v j f) :
    Signal m B s u i v f (B v).atN (line X r.pivot) := by
  rw [d.cut,← a.original p]
  exact l.signal

theorem fixed (p : Loose m B s v j w k g) (d : Signal m B s v j w g G r)
    (l : Wire m B s u i v j f) (z : v=w ∨ u<v) (b : x≤cell m i (s+1)) :
    move X r ((B u).atN x)=(B u).atN x := by
  apply move_low
  rw [d.min]
  rcases l.levels.eq_or_lt with rfl|e
  · have t := z.resolve_right (Nat.lt_irrefl _)
    rw [beginAt,if_pos t]
    apply (a.end_before p).track.strict
    · exact b.trans_lt (slot_lt (l.progress rfl) (Nat.succ_le_succ (l.horiz rfl).2.1))
    exact (wall_lt ..).le
  have t := a.old _ (e.trans_le p.levels)
  exact ((t.track.strict (b.trans_lt ((l.vert e).2.center l.grade)) le_rfl).trans_le
    (a.before _ _ e p.levels)).trans_le ((a.end_before p).track.le (Nat.zero_le _)
      (by unfold beginAt;split; exact (wall_lt ..).le;omega))

theorem sends (p : Loose m B s v j w k g) (d : Signal m B s v j w g G r)
    (t : OK X r) (aG : ∀ i, i<wall m k → G i=(B w).atN i)
    (b : x<cell m j s) : move X r ((B v).atN x)=G (span m g x) := by
  rcases lt_or_ge x (beginAt m v j w) with e|e
  · by_cases l : v=w
    · subst w
      rw [beginAt,if_pos rfl] at e
      have u : span m g x=x :=
        (span_same e (g:=id) (fun _ a => p.small rfl a)).trans (span_id _ _)
      rw [u,aG _ (e.trans_le (wall_mono (p.progress rfl).le))]
      apply move_low
      rw [d.min,beginAt,if_pos rfl]
      exact (a.end_before p).track.strict e (wall_lt ..).le
    rw [beginAt,if_neg l] at e
    omega
  exact d.send t e b

end Room
end GapStudy.Station
