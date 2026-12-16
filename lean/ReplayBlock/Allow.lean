import ReplayBlock.Setup

/-! The premise for recopying a row strictly below the chosen cell.
In the vertical case composition with an auxiliary source is allowed
only when the target is also auxiliary. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Tower (Warp)
variable {m s t u v i j x y n r : ℕ} {B : Book} {p w : Position m}
  {Y : Diagram} {f g F : Fn}

theorem Through.allow (h : Through m B s u i v j F) (b : 0 < i)
    (a : Direct m B t r x u y f) (l : cell m y t<cell m i s) :
    Sent m B u v F t r x y f := by
  rcases h.wire.levels.eq_or_lt with e|e
  · subst v
    exact carry_low a l h.wire.grade (.inl b) (.refl ..) (fun _ k => h.wire.small rfl k)
      (fun t k => by rw [h.wire.last];exact (h t k.le).jump)
  have d : Edge m B t u y v (F y) F := by
    rcases (cell_order a.wire.grade h.wire.grade).mp l with q|⟨rfl,q⟩
    · exact h.front e q _ a.wire.grade
    rw [h.wire.last]
    exact h _ q.le
  constructor
  · rintro rfl
    exact a.edge.shift d e
  intro b
  exact a.edge.comp d (.inr ((Nat.eq_zero_or_pos x).symm.imp_right fun z =>
    (congrArg F (a.wire.no_aux b z)).trans (h.wire.earlier e)))

namespace Wire
variable (h : Wire m B s u i v j f)

def warp (h : Wire m B s u i v j f) (l : 0 < i) : Warp :=
  ⟨limitFn i j f,(limit_low l).trans (h.first l),h.inc.extend⟩

include h
theorem warp_last (l : 0 < i) : h.warp l i=j := limit_now ..
theorem warp_agree (l : 0 < i) : Agree i f (h.warp l) := h.inc.agree.symm
theorem warp_tail (l : 0 < i) (b : i≤x) : h.warp l x=x+(j-i) := by
  have q := (h.warp l).grows i
  rw [h.warp_last l] at q
  change limitFn i j f x=_
  rw [limit_high b]
  omega

end Wire

theorem Through.start (h : Through m w.B s u i w.u j f) (z : 0 < i) (t : s≤m)
    (a : cell m j s≤top m (w.c w.n)) (g : s=0 ∨ w.c 0≤j) :
    Start w s u i j (h.wire.warp z) :=
  ⟨z,t,h.wire.levels,h.wire.warp_last z,fun _ l => h.wire.warp_tail z l,a,g,
    fun _ _ _ _ _ => (h.change (h.wire.warp_agree z)).allow z⟩

theorem identity_start (t : 0 < i) (p : i<w.c 0) :
    Start w 0 w.u i i plain := by
  refine ⟨t,Nat.zero_le _,le_rfl,rfl,fun _ _ => by simp,
    (cell_mono p.le le_rfl).trans w.start,.inl rfl,?_⟩
  exact fun _ _ _ _ _ a t => (Drift.same _ _ _ _).move a.edge t.le

#print axioms Through.start
end GapStudy.Station
