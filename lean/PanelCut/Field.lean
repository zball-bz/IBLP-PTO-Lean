import PanelCut.Trim

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

structure Field (A : World) (k s t i : A.N) : Prop where
  icon : Icon A s t i (φ A k i)
  leg : 0 < i → Leg A k s t i
  small : i<P A k → hot A s i → Rejoin A k s t i
  root : i=P A k → q A t (φ A k i)=φ A k (q A s i)
  high : P A k < i → q A t (φ A k i)=φ A k (q A s i)+width A k s t (q A s i)
  pass : P A k ≤ i → hot A s i → RunHot A k s t i
  idle : P A k ≤ i → ¬hot A s i → ¬hot A t (φ A k i)

theorem Reply.field (d : Reply A s k t) (m : on A s i) : Field A k s t i := by
  have a := d.track
  refine ⟨a.icon m,a.allLeg m,a.low.relay _ m,?_,?_,a.pass _ m,a.idle _ m⟩
  · rintro rfl;exact a.root
  intro h
  have g := d.src.1.stem
  have e := g.parent _ m (d.gate.pos.trans h)
  exact a.attachTo _ _ e (g.tight _ _ _ e d.gate.cut h)

theorem assemble (g : Gate A k s) (z : raw A t=done A k (size A (raw A s)))
    (endAt : tip A t=φ A k (tip A s)+width A k s t (tip A s))
    (all : ∀ i, on A s i → Field A k s t i) : Track A k s t := by
  refine ⟨⟨fun i m _ => (all i m).icon,fun i m l _ => (all i m).leg l,
    fun i m => (all i m).small⟩,z,fun i m _ => (all i m).icon,
    fun i m l => (all i m).leg (g.pos.trans_le l),(all _ g.cut).root rfl,
    fun i m => (all i m).pass,fun i m => (all i m).idle,?_,endAt⟩
  intro i j e l
  have p := (all j e.right).high (l.trans_lt e.lt)
  rwa [e.qeq] at p

theorem Gate.below (g : Gate A k s) (n : on A s i) (l : i<j) (b : P A k≤j) :
    φ A k i<φ A k j := by
  suffices d : ∀ k s i j, Gate A k s → on A s i → i<j → P A k≤j →
      φ A k i<φ A k j from d _ _ _ _ g n l b
  apply Arith.transfer (P:=fun A => ∀ k s i j, Gate A k s → on A s i → i<j → P A k≤j →
      φ A k i<φ A k j)
  · route_form
  intro k s i j g n l b
  rw [lt_std] at l
  rw [le_std,P_std] at b
  rw [lt_std,φ_std,φ_std]
  exact (real_block g).toSetUp.strict (real_sends g n) (fun _ t => (b.not_gt t).elim) l

theorem Gate.positive (g : Gate A k s) (l : P A k ≤ i) : 0<φ A k i := by
  rcases l.eq_or_lt with eq|l
  · rw [←eq,g.main];exact (zero_bound _ _).trans_lt (lt_succ.mpr le_rfl)
  exact (zero_bound _ _).trans_lt (g.below g.cut l l.le)

theorem Reply.sideBefore (d : Reply A s k t) (n : on A s i) (h : P A k ≤ i) (z : hot A s i)
    (l : j≤len A (pad A k i)+1) : on A t (side A k i j) ∧ side A k i j<φ A k i := by
  have e := d.src.1.link _ n z
  have w := d.gate.strict e.source.right n e.eLt
  have m := e.source.right
  have a := (zero_bound _ _).trans_lt e.source.lt
  rw [d.toSide n h z]
  rw [d.hotPad n h z] at l
  refine ⟨d.part_on m a l,?_⟩
  change j≤midLen A k s t (Moves.e A s i)+1 at l
  rcases l.eq_or_lt with rfl|l
  · rw [partEnd];exact w
  exact (d.part_before m a (lt_succ.mp l)).trans w

theorem Reply.first_le (d : Reply A s k t) (n : on A s i) (z : 0 < i) :
    part A k s t i 1≤φ A k i := by
  have t0 := zero_bound A (midLen A k s t i)
  rcases t0.eq_or_lt with eq|b
  · have u := partEnd A k s t i
    rw [←eq,zero_add] at u;exact u.le
  have v := succ_le.mpr b
  rw [zero_add] at v
  exact (d.part_before n z v).le

#print axioms Reply.sideBefore
#print axioms assemble

end
end GapStudy.ThreeSort.Local.Arith.Moves
