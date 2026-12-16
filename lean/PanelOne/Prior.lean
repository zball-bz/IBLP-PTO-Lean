import PanelOne.Eliminate

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem shut.single (w : Stem A s) (e : edge A s i j) (h : ¬start A s j) : shut A s i j := by
  intro x m l u
  rw [le_antisymm u (w.between e m l)]
  exact h
theorem shut.join (a : shut A s x i) (h : shut A s i j) : shut A s x j := by
  intro z n l e
  rcases le_or_gt z i with d|d
  · exact a z n l d
  exact h z n d e
theorem shut.sub (a : shut A s i j) (l : i≤x) (b : y≤j) : shut A s x y :=
  fun z n p t => a z n (l.trans_lt p) (t.trans b)

theorem quiet_moved (A : World) (s k t x y : A.N) :
    Reply A s k t → on A s x → on A s y → x≤y → shut A s x y →
      shut A t (φ A k x) (φ A k y) := by
  refine strong4 (F:=fun A s k t x y => Reply A s k t → on A s x → on A s y → x≤y → shut A s x y →
      shut A t (φ A k x) (φ A k y))
    (by intros;route_form) A s k t x ?_ y
  intro y ih h a d l c
  rcases l.eq_or_lt with rfl|l
  · exact fun _ _ z b => (z.not_ge b).elim
  have p := (zero_bound _ _).trans_lt l
  have e := h.src.1.stem.parent _ d p
  have b := ih _ e.lt h a e.left (h.src.1.stem.tight _ _ _ e a l) (c.sub le_rfl e.lt.le)
  exact b.join ((h.track.allLeg d p).cont (c y d l le_rfl))


theorem Reply.quiet (d : Reply A s k t) (a : on A s x) (h : on A s y) (l : x≤y)
    (c : shut A s x y) : shut A t (φ A k x) (φ A k y) :=
  quiet_moved _ _ _ _ _ _ d a h l c

namespace Previous
variable (d : Previous A s r n t)
local notation "K" => block A s r n
include d

theorem point (m : on A s i) : Icon A s t i (prev A K i) := by
  rcases d with ⟨rfl,rfl⟩|⟨a,rfl,h⟩
  · rw [prev_zero];exact ⟨m,rfl,Iff.rfl⟩
  rw [prev_next];exact h.track.icon m

theorem fixed (e : Literal A r) (l : i<minPt A r) : prev A K i=i := by
  rcases d with ⟨rfl,_⟩|⟨a,rfl,h⟩
  · rw [prev_zero]
  rw [prev_next];exact h.gate.old (by rw [blockBase e];exact l)

theorem low (e : Literal A r) (m : on A s i) (l : i<minPt A r) : Icon A s t i i := by
  have p := d.point m
  rwa [d.fixed e l] at p

theorem strict (m : on A s i) (p : on A s j) (l : i<j) :
    prev A K i<prev A K j := by
  rcases d with ⟨rfl,_⟩|⟨a,rfl,h⟩
  · rw [prev_zero,prev_zero];exact l
  rw [prev_next,prev_next];exact h.gate.strict m p l

theorem early (e0 : Literal A r) (m : on A s i) (l : i<pivot A r) (z : hot A s i) :
    Ray A t (rho A s i) (e A s i) (prev A K i) := by
  rcases d with ⟨rfl,rfl⟩|⟨a,rfl,h⟩
  · rw [prev_zero];exact Ray.one m z le_rfl rfl
  rw [prev_next];exact h.track.low.relay _ m (by rw [blockP e0];exact l) z

theorem segment (m : on A s i) (p : on A s j) (l : i≤j) (y : shut A s i j) :
    shut A t (prev A K i) (prev A K j) := by
  rcases d with ⟨rfl,rfl⟩|⟨a,rfl,h⟩
  · rw [prev_zero,prev_zero];exact y
  rw [prev_next,prev_next];exact h.quiet m p l y

theorem first (w : Route A s) (e : Literal A r) (g : on A s j) (p : 0<j)
    (l : j<pivot A r) (q0 : j≤minPt A r) :
    edge A t (q A s j) j ∧ (slot A s j=0 → slot A t j=0) := by
  rcases d with ⟨_,rfl⟩|⟨a,rfl,h⟩
  · exact ⟨w.stem.parent _ g p,id⟩
  have t := h.track.allLeg g p
  have z := t.fixed (by rw [blockP e];exact l) (by rw [blockBase e];exact q0)
  have u := w.stem.parent j g p
  have v := (h.arc g p).head
  change edge A _ _ (part A _ _ _ j 1) at v
  rw [z,h.gate.old (by rw [blockBase e];exact u.lt.trans_le q0)] at v
  exact ⟨v,fun r => z ▸ t.first r⟩

theorem pivotEdge (e : Literal A r) (m : on A s (pivot A r)) (p : 0<pivot A r) (w : Route A s) :
    edge A t (prev A K (q A s (pivot A r))) (prev A K (pivot A r)) := by
  rcases d with ⟨rfl,rfl⟩|⟨a,rfl,h⟩
  · rw [prev_zero,prev_zero];exact w.stem.parent _ m p
  have t := h.copyRoot
  rw [blockP e] at t
  rw [prev_next,prev_next];exact t

theorem last (e : Literal A r) (p : hot A s (tip A s) → rho A s (tip A s)=pivot A r) :
    tip A t=prev A K (tip A s) := by
  rcases d with ⟨rfl,rfl⟩|⟨a,rfl,h⟩
  · rw [prev_zero]
  rw [prev_next,h.track.tip]
  by_cases y : hot A s (tip A s)
  · have z := h.rootShort
    rw [blockP e] at z
    rw [width_hot y,p y,z,add_zero]
  rw [width_cold y,add_zero]

theorem replaced (e : Literal A r) (h : Ray A s y y i) (l : y<minPt A r) :
    Ray A t y y (prev A K i) := by
  rcases d with ⟨rfl,rfl⟩|⟨a,rfl,u⟩
  · rw [prev_zero];exact h
  rw [prev_next]
  exact u.fixedRay h (by rw [blockBase e];exact l)

#print axioms segment
#print axioms replaced
end Previous

end
end GapStudy.ThreeSort.Local.Arith.Moves
