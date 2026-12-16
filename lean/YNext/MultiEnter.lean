import YNext.MultiPairEdit

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)


theorem LastPair.image (t : LastPair s i) (a : Lawful m s) (u : Use m s k g d) :
    LastPair d (φ B.A k i) := by
  have p := u.reply
  have y : tip B.A (sheet d)=φ B.A k (tip B.A (sheet s)) := by
    rw [p.track.tip,width_cold t.idle,add_zero]
  have e := t.follows a
  obtain ⟨_,v,r⟩ := e.beforeOne (t.one a)
  constructor
  · rw [y]
    exact u.legal.blue_adjacent (p.track.icon t.adj.left).marked (p.track.icon t.adj.right).marked
      (p.gate.strict t.adj.left t.adj.right t.adj.lt)
      (by rw [u.old _ t.adj.left,u.old _ t.adj.right];exact e.1)
      (by rw [u.old _ t.adj.left,u.old _ t.adj.right];exact v)
      (by rw [u.old _ t.adj.left,u.old _ t.adj.right];exact r)
      (by rw [u.old _ t.adj.right];exact t.one a)
  · rw [y,(p.track.icon t.adj.right).slot];exact t.blue
  · exact mt p.tipHot.mp t.idle
  · exact (zero_bound _ _).trans_lt (p.gate.strict a.stem.root t.adj.left t.pos)
  exact mt (p.track.icon t.adj.left).start.mp t.cont

namespace Dropped
variable (b : Dropped m s d i)
include b

theorem earlier_offer (p : Offer m d k g) (v : P B.A k≤ i) : Offer m s k g := by
  rw [Offer,b.same] at p
  refine ⟨p.1,p.2.1,?_⟩
  intro j n l
  have h : listed d j := by unfold listed;rw [b.same];exact n
  exact (p.2.2 _ h l).trans (b.keep _ n (l.trans_le v))

theorem at_end (p : Offer m d k g) (v : P B.A k=tip B.A (sheet s)) :
    tip B.A (sheet g)=φ B.A k i ∧ stamp m g (tip B.A (sheet g))=stamp m d i ∧
    ¬hot B.A (sheet g) (tip B.A (sheet g)) := by
  have u := b.last.adj
  have q : Arith.Moves.q B.A (sheet d) (P B.A k)=i := by rw [v,←b.same];exact u.qeq
  have e := p.2.1.endAt.trans (congrArg _ q)
  refine ⟨e,?_,?_⟩
  · rw [e,p.2.2 _ u.left (b.pair.adj.lt.trans_eq v.symm)]
  intro h
  have y := p.2.1.pending.mp h
  rw [q] at y
  exact b.last.dormant b.lawful y

theorem rise_supply (a : Lawful m s) (z : Game T R) (p : Call R d k g)
    (v : P B.A k=tip B.A (sheet s)) :
    ∃ h, Call R s k h ∧ sheet h=sheet g ∧ EarlierPair m g h (φ B.A k i) := by
  obtain ⟨q₀,e,u⟩ := b.at_end p.1 v
  have y := ((z.read _ _).mp p.2).2
  obtain ⟨h,t,c,w,r⟩ := y.increase z u (by rw [e];exact b.last.zero b.lawful)
    (U:=stamp m s i) (by rw [e];exact b.lower) (b.pair.zero a)
  have d₀ : tip B.A (sheet h)=φ B.A k i := by rw [t,q₀]
  have f : EarlierPair m g h (φ B.A k i) := by
    intro j l e
    exact c.keep _ (by unfold listed;rw [t];exact l) (e.trans_eq d₀.symm)
  refine ⟨h,z.call ?_ a r,t,f⟩
  have m₀ := p.1
  rw [Offer,b.same] at m₀
  refine ⟨m₀.1,by rw [t];exact m₀.2.1,?_⟩
  intro j n l
  have e := a.stem.tight _ _ _ b.pair.adj n (l.trans_eq v)
  rcases e.eq_or_lt with e|e
  · subst j;rw [←d₀];exact w
  have u := (m₀.2.1.low.point _ n l).marked
  have n' : listed d j := by unfold listed;rw [b.same];exact n
  rw [f _ u (m₀.1.strict n b.pair.adj.left e),p.1.2.2 _ n' l,b.keep _ n e]

theorem change_call (a : Lawful m s) (z : Game T R) (p : Call R d k g) :
    ∃ h, Call R s k h ∧ sheet h=sheet g ∧ EarlierPair m g h (φ B.A k i) := by
  rcases le_or_gt (P B.A k) i with l|l
  · exact ⟨g,z.call (b.earlier_offer p.1 l) a ((z.read _ _).mp p.2).2,rfl,fun _ _ _ => rfl⟩
  have q := p.1.1.cut
  rw [b.same] at q
  exact b.rise_supply a z p ((b.pair.tail a q l.le).resolve_left l.ne')

end Dropped

#print axioms LastPair.image
#print axioms Dropped.change_call

def ExtraAt (m : ℕ) (s : B.O) (i : B.N) (V : Moment B (m+1)) :=
  hot B.A (sheet s) i ∧ V.owner=(stamp m s i).owner ∧
    Allows (stamp m s (rho B.A (sheet s) i)).owner V.digit ∧
    V.fee<(stamp m s (rho B.A (sheet s) i)).fee

structure Entered (m : ℕ) (s d : B.O) (i j : B.N) : Prop where
  point : stamp m d j=stamp m s i ∨ ExtraAt m s i (stamp m d j)
  pending : hot B.A (sheet d) j →
    hot B.A (sheet s) i ∧ stamp m d (rho B.A (sheet d) j)=stamp m s (rho B.A (sheet s) i)

namespace Use
variable (u : Use m s k g d)
include u

theorem enter_root (p : edge B.A (sheet s) i (P B.A k)) :
    Entered m s d i (φ B.A k i) := by
  refine ⟨.inl (u.old _ p.left),?_⟩
  intro t
  have w := u.reply
  have a := u.step.supply
  have c := (u.step.low _ (w.gate.strict p.left p.right p.lt)).symm
  have n := (w.track.icon p.left).marked
  have r : tip B.A (sheet g)=φ B.A k i := a.endAt.trans (congrArg _ p.qeq)
  have v := (c.hot n).mp t
  have v₀ := v
  rw [←r] at v₀
  have z := a.pending.mp v₀
  have y := a.dest v₀
  rw [p.qeq] at z y
  rw [c.rho n t,←r,y]
  have h := (w.src.1.link _ p.left z).dest w.src.1
  have e := u.old _ h.1
  rw [w.gate.old (w.gate.hotBelow w.src.1 p.left z p.lt).2] at e
  exact ⟨z,e⟩

theorem enter_old (a : Lawful m s) (h : listed s i) (l : P B.A k≤ i) :
    Entered m s d i (φ B.A k i+width B.A k (sheet s) (sheet d) i) := by
  constructor
  · rcases (zero_bound B.A (width B.A k (sheet s) (sheet d) i)).eq_or_lt with e|e
    · rw [←e,add_zero];exact .inl (u.old _ h)
    exact .inr (u.raised a h l e le_rfl)
  intro b
  have z : hot B.A (sheet s) i := by
    apply Classical.byContradiction
    intro t
    rw [width_cold t,add_zero] at b
    exact u.reply.track.idle _ h l t b
  rw [((u.reply.track.pass i h l z).head _ le_rfl b).2 rfl]
  exact ⟨z,u.old _ ((a.route.link _ h z).dest a.route).1⟩

theorem incoming (a : Lawful m s) (p : edge B.A (sheet s) r i) (l : P B.A k≤ i)
    (h : edge B.A (sheet d) j (φ B.A k i)) : Entered m s d r j := by
  rcases l.eq_or_lt with e|e
  · subst i
    have q := h.qeq.symm.trans (u.reply.copyRoot.qeq.trans (congrArg _ p.qeq))
    rw [q]
    exact u.enter_root p
  have x := a.stem.tight _ _ _ p u.reply.gate.cut e
  rw [h.qeq.symm.trans (u.reply.track.attachTo _ _ p x)]
  exact u.enter_old a p.left x

theorem margin_high (a : Lawful m s) (l : P B.A k≤ i) (n : listed s i)
    (_e : ¬start B.A (sheet s) i) (_r : Promote U (stamp m s i)) (z : U.slot=0)
    (t : Margin s i U) : Margin d (φ B.A k i) U := by
  have q := a.stem.parent _ n (u.reply.gate.pos.trans_le l)
  obtain ⟨w,v⟩ := t _ q
  intro j h
  have g := u.incoming a q l h
  constructor

  · rcases g.point with y|⟨x,o,b,d⟩
    · rw [y];exact w
    exact ⟨o.trans w.1,.inl ⟨z,v x _ b d⟩⟩
  intro y
  obtain ⟨x,f⟩ := g.pending y
  rw [f];exact v x

end Use

#print axioms Use.incoming
#print axioms Use.margin_high
end
end YNext.Inside.Language.Multi
