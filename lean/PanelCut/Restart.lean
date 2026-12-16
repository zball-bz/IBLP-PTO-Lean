import PanelCut.Field

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem Arc.le (a : Arc A s x l y) (h : Stem A s) (b : j≤len A l+1) :
    atStep A x l y j≤y := by
  rcases b.eq_or_lt with eq|g
  · rw [eq,at_end]
  exact (a.atLt h (lt_succ.mp g)).le

theorem Common.arc (a : Common A s t i) (h : Stem A s) (g : Arc A s x l y) (b : y ≤ i) :
    Arc A t x l y :=
  ⟨g.1,fun _ e => a.edges (g.step e) ((g.le h (add_le_add_left e _)).trans b)⟩

theorem Agrees.shut (a : Agrees A s t i) (h : y < i) (c : Moves.shut A s x y) :
    Moves.shut A t x y := by
  intro j n l p b
  have m := (a.before _ (p.trans_lt h)).symm
  exact c j (m.on.mp n) l p ((m.start n).mp b)

theorem Agrees.q (a : Agrees A s t n) (h : 0 < i) (l : i<n) : Moves.q A t i=Moves.q A s i := by
  rw [Moves.q,Moves.q,a.rows _ h l]
theorem Agrees.p (a : Agrees A s t n) (h : 0 < i) (l : i<n) : Moves.p A t i=Moves.p A s i := by
  rw [Moves.p,Moves.p,a.rows _ h l]
theorem Agrees.e (a : Agrees A s t n) (h : 0 < i) (l : i<n) : Moves.e A t i=Moves.e A s i := by
  rw [Moves.e,Moves.e,a.rows _ h l]

structure Continues (A : World) (k s t u v n : A.N) : Prop where
  old : Reply A s k t
  cut : P A k≤n
  left : Agrees A s u n
  right : Agrees A t v (φ A k n)
  stem : Stem A v

namespace Continues
variable (a : Continues A k s t u v n)
include a

theorem below (m : on A s i) (l : i<n) : φ A k i<φ A k n :=
  a.old.gate.below m l a.cut

theorem early (m : P A k ≤ i) (l : i<n) (d : j≤len A (pad A k i)) :
    φ A k i+j<φ A k n := (add_le_add_right d _).trans_lt (a.old.gate.disjoint m l)

theorem interval (m : on A s i) (p : 0 < i) (l : i<n) : mid A k u v i=mid A k s t i := by
  have e := a.old.arc m p
  have q := (a.right.common (a.below m l)).arc a.old.out.1.stem e le_rfl
  unfold mid
  rw [a.left.q p l];exact arc_calculate _ _ _ _ _ a.stem q

theorem amount (m : on A s i) (l : i<n) : width A k u v i=width A k s t i := by
  have e := a.left.before _ l
  by_cases h : hot A s i
  · have z := (a.old.src.1.link _ m h).dest a.old.src.1
    rw [width_hot h,width_hot ((e.hot m).mp h),←e.rho m h,midLen,midLen,
      a.interval z.1 z.2.1 (z.2.2.2.2.trans l)]
  rw [width_cold h,width_cold (mt (e.hot m).mpr h)]

theorem side_slot (m : on A s i) (h : P A k ≤ i) (z : hot A s i)
    (l : i<n) (p : j≤len A (pad A k i)+1) :
    slot A v (side A k i j)=slot A t (side A k i j) := by
  obtain ⟨u,d⟩ := a.old.sideBefore m h z p
  exact ((a.right.before _ (d.trans (a.below m l))).slot u).symm

theorem run (m : on A s i) (h : P A k ≤ i) (z : hot A s i) (l : i<n) :
    RunHot A k u v i := by
  have b := a.old.track
  have d := b.pass i m h z
  have f := b.distance m h
  have c {j} (e : j≤width A k s t i) := a.right.before _ (a.early h l (e.trans f))
  rw [RunHot_iff,a.amount m l]
  refine ⟨d.wide,fun _ e => (c e).on.mp (d.on _ e),?_,?_,?_⟩
  · intro j p e
    rw [←(c e).start (d.on _ e),←(c e).slot (d.on _ e),
      a.side_slot m h z l ((e.trans f).trans (le_self_add))]
    exact d.new j p e
  · intro j e
    rw [←(c e).hot (d.on _ e),a.side_slot m h z l (add_le_add_left (e.trans f) _)]
    exact d.active _ e
  intro j e v0
  have y := ((c e).hot (d.on _ e)).mpr v0
  rw [←(c e).rho (d.on _ e) y,←(a.left.before i l).rho m z]
  exact d.head _ e y

#print axioms run
end Continues

end
end GapStudy.ThreeSort.Local.Arith.Moves
