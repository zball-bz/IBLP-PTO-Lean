import YNext.GamePairTable

/-! Move questions from a dropped pair to the original pair.
At the last cut the supplier ends at the image of the first point,
so the independent endpoint-increase theorem applies. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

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
end
end YNext.Inside.Language
