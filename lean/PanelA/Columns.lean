import PanelA.Width

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

theorem fixed_ray (A : World) (s k t y b : A.N) :
    Reply A s k t → Ray A s y y b → y<base A k → Ray A t y y (φ A k b) := by
  refine strong4 (F:=fun A s k t y b => Reply A s k t → Ray A s y y b → y<base A k → Ray A t y y (φ A k b))
    (by intros;route_form) A s k t y ?_ b
  intro b ih d r l
  obtain ⟨n,a,u⟩ := r.active
  have h := d.src.1.link _ n a
  have eq := d.partAfter h.source
  rcases lt_or_ge b (P A k) with f|f
  · have g := (d.track.low.relay b n f a)
    have m := g
    unfold Rejoin at m
    have p : Ray A t y (e A s b) (φ A k b) := m.relax u
    rcases r.cases d.src.1 with t|⟨_,z⟩
    · rwa [t] at p
    have a0 := d.gate.hotBelow d.src.1 n a f
    rw [d.partFirst h.source.right ((zero_bound _ _).trans_lt h.source.lt) a0.1] at eq
    have prev := ih _ h.pLt d z l
    rw [←eq.qeq] at prev
    exact prev.join p d.out.1
  have g := d.firstRay n a f (r.info d.src.1).1 u l
  rw [d.gate.old l] at g
  rcases r.cases d.src.1 with t|⟨_,z⟩
  · rwa [t,d.partFirst (r.info d.src.1).1 (r.info d.src.1).2.1 l] at g
  have prev := ih _ h.pLt d z l
  rw [←eq.qeq] at prev
  exact prev.join g d.out.1


theorem ray_position (A : World) (s k t y j b : A.N) :
    Reply A s k t → Ray A s y y b → base A k≤y → 0<j → j≤midLen A k s t y →
      slot A t (φ A k b+j)=slot A t (part A k s t y j) := by
  refine strong5 (F:=fun A s k t y j b => Reply A s k t → Ray A s y y b → base A k≤y → 0<j → j≤midLen A k s t y →
      slot A t (φ A k b+j)=slot A t (part A k s t y j))
    (by intros;route_form) A s k t y j ?_ b
  intro b ih d r l j0 a
  obtain ⟨n,z,_⟩ := r.active
  have v := d.rayWidth r l
  have t' := ((d.track.pass _ n v.1 z).new _ j0 (a.trans_eq v.2.symm)).2
  rw [d.toSide n v.1 z] at t'
  rcases r.cases d.src.1 with e|⟨_,u⟩
  · rwa [e] at t'
  have q := d.rayWidth u l
  have h := d.src.1.link _ n z
  rw [d.partEq h.source q.1 (a.trans_eq q.2.symm)] at t'
  exact t'.trans (ih _ h.pLt d u l j0 a)


namespace Reply
variable (d : Reply A s k t)
include d

theorem fixedRay (r : Ray A s y y b) (l : y<base A k) :
    Ray A t y y (φ A k b) := fixed_ray _ _ _ _ _ _ d r l

theorem rayPosition (r : Ray A s y y b) (l : base A k≤y)
    (j0 : 0<j) (a : j≤midLen A k s t y) :
    slot A t (φ A k b+j)=slot A t (part A k s t y j) :=
  ray_position _ _ _ _ _ _ _ d r l j0 a

theorem rayMark (r : Ray A s y y b) (l : base A k≤y) (a : j≤midLen A k s t y) :
    slot A t (side A k b (j+1))=slot A t (part A k s t y (j+1)) := by
  obtain ⟨n,z,_⟩ := r.active
  have h := d.src.1.link _ n z
  have v := d.rayWidth r l
  rw [d.toSide n v.1 z]
  rcases r.cases d.src.1 with e|⟨_,u⟩
  · rw [e]
  rcases a.eq_or_lt with eq|w
  · have f : midLen A k s t (e A s b)=midLen A k s t y := by
      have g := d.rayPad r l
      rw [d.hotPad n v.1 z] at g
      exact g
    rw [eq,partEnd,←f,partEnd,(d.track.icon h.source.right).slot,h.boundary,
      (d.track.icon (r.info d.src.1).1).slot,(r.info d.src.1).2.2.1]
  have q := d.rayWidth u l
  have k := succ_le.mpr w
  rw [d.partEq h.source q.1 (k.trans_eq q.2.symm)]
  exact d.rayPosition u l ((zero_bound _ _).trans_lt (lt_succ.mpr le_rfl)) k

theorem rayOn (r : Ray A s y y b) (l : base A k≤y) (a : j≤midLen A k s t y) :
    on A t (φ A k b+j) :=
  let h := d.rayWidth r l
  d.track.present r.active.1 h.1 (a.trans_eq h.2.symm)

#print axioms fixedRay
#print axioms rayMark
end Reply

end
end GapStudy.ThreeSort.Local.Arith.Moves
