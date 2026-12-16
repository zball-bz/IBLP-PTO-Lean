import ZThree.TerminalRank

/-! Lifting a request from a projection to the old board. A
raised endpoint needs a new reading of the very same supplier
under its original smaller bound. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}


theorem Fold.supply (f : Fold t d s) (a : Board t d) (q : SuppliesBoard t s k u) :
    SuppliesBoard t d k u := by
  have z := f.numeric.bounds _ q.gate.cut
  have c := f.numeric.gate a.live.1 q.gate
  have b := a.live.1.stem.parent _ c.cut c.pos
  refine ⟨c,f.numeric.supply a.live.1 q.gate q.supply,?_,?_,?_⟩
  · intro i n l
    exact (q.points i (f.numeric.inside n (l.le.trans z)) l).trans
      (f.recognized.below n (l.trans_le z))
  · intro i n l h
    have v := f.numeric.inside n (l.le.trans z)
    have h' := ((f.numeric.common.before i (l.trans_le z)).hot n).mp h
    erw [←f.recognized.center,←f.relays i v (l.trans_le z) h']
    exact q.graphs _ v l h'
  intro h
  have y := f.numeric.inside b.left (b.lt.le.trans z)
  have e := q.supply.pending.mp h
  unfold Arith.Moves.q at e
  rw [f.numeric.raw] at e
  erw [←f.relays _ y (b.lt.trans_le z) e]
  have v := q.limited h
  unfold Arith.Moves.q at v
  rwa [f.numeric.raw] at v

theorem SuppliesBoard.held_fixed (s : SuppliesBoard t d k u) (p : Paint t v d)
    (a : Board t u) (e : base A k=Arith.Moves.P A k)
    (h : hot A (sheet u) (tip A (sheet u))) :
    Held (pos u (Arith.Moves.e A (sheet u) (tip A (sheet u))))
      (cutAt t d k) (J u (tip A (sheet u))) := by
  have y := p.base.live.1.stem.parent _ s.gate.cut s.gate.pos
  have g := s.supply.pending.mp h
  have f := p.base.live.1.link _ y.left g
  have z := (zero_bound _ _).trans_lt f.pLt
  have l := s.gate.old (y.lt.trans_eq e.symm)
  have m : Arith.Moves.e A (sheet u) (tip A (sheet u))=
      Arith.Moves.e A (sheet d) (Arith.Moves.q A (sheet d) (Arith.Moves.P A k)) := by
    erw [s.supply.endAt,l]
    unfold Arith.Moves.e
    erw [s.supply.raw,front_rows A _ _ _ s.gate z (p.base.live.1.stem.bounded _ y.left)]
  have u := f.eLt.trans y.lt
  have w := s.points _ f.source.right u
  erw [s.gate.old (u.trans_eq e.symm)] at w
  erw [s.fixed p.base a e h,m,w]
  exact p.given _ _ y g

theorem Fold.restore_tip (f : Fold t d s) (q : SuppliesBoard t s k u)
    (p : Paint t v d) (w : Board t u) (a : RoomFor t (cutAt t s k) (cutSlot t s k) u)
    (h : hot A (sheet u) (tip A (sheet u))) :
    Held (pos u (Arith.Moves.e A (sheet u) (tip A (sheet u))))
      (cutAt t d k) (J u (tip A (sheet u))) := by
  have e := f.supply p.base q
  have y := p.base.live.1.stem.parent _ e.gate.cut e.gate.pos
  have l := (p.base.live.1.next _ _ y (e.supply.pending.mp h)).2
  have old : cutAt t s k=cutAt t d k → Held (pos u (Arith.Moves.e A (sheet u) (tip A (sheet u))))
      (cutAt t d k) (J u (tip A (sheet u))) := by
    intro v
    erw [←v]
    exact a.arrows _ w.live.1.stem.top h
  rcases (f.numeric.bounds _ q.gate.cut).eq_or_lt with m|b
  · erw [m] at l
    rcases f.last with z|z|z
    · apply old
      unfold cutAt
      erw [m]
      exact z.2.2
    · exact (z.1 l).elim
    have r : start A (sheet s) (Arith.Moves.P A k) := by erw [m];exact z.2.2.1
    have k' := q.gate.le.eq_or_lt.resolve_right fun v => q.gate.shut _ q.gate.cut v le_rfl r
    exact e.held_fixed p w k' h
  exact old (f.positions _ q.gate.cut b)

#print axioms Fold.restore_tip

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Fold.ask (f : Fold t d s) (p : Paint t v d) (h : W.has d)
    (w : Board t s) (b : W.has s) (a : Plays t H v θ)
    (q : Challenge t v G θ s k u) : Challenge t v G θ d k u := by
  have e := f.supply p.base q.boundary
  have y := p.base.live.1.stem.parent _ e.gate.cut e.gate.pos
  have l := q.paint w b a
  have r := q.room w b a
  have g := Scope.lower h (p.base.pos_lt e.gate.cut)
  have z := p.selected _ e.gate.cut
  have m : Here (cutSlot t d k) := nat_mem _ _
  refine ⟨e,q.earlier.rebound a (Scope.lower b (q.bound w)) ⟨g,z⟩ m ?_⟩
  refine l.room_last H (q.owned w b H) m ?_ (f.restore_tip q.boundary p l.base r)
  erw [e.supply.endAt,e.points _ y.left y.lt,(e.supply.low.point _ y.left y.lt).slot]
  exact p.edge_rank y

#print axioms Fold.ask
end GapStudy.ThreeSort.Local.Obj.Lab
