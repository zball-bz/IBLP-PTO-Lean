import YNext.GamePairCall

/-! The incoming edge of an old high point arrives either from
its previous parent or the last inserted copy. The pending label
at this parent still names the original closed destination. -/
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


def ExtraAt (m : ℕ) (s : B.O) (i : B.N) (V : Moment B (m+1)) :=
  hot B.A (sheet s) i ∧ V.owner=(stamp m s i).owner ∧
    V.band=(stamp m s (rho B.A (sheet s) i)).band ∧
    V.digit<(stamp m s (rho B.A (sheet s) i)).digit ∧ V.slot=0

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
    (e : ¬start B.A (sheet s) i) (r : Promote U (stamp m s i)) (z : U.slot=0)
    (t : Margin s i U) : Margin d (φ B.A k i) U := by
  have q := a.stem.parent _ n (u.reply.gate.pos.trans_le l)
  obtain ⟨w,v⟩ := t _ q
  intro j h
  have g := u.incoming a q l h
  constructor
  · rcases g.point with y|⟨x,o,b,d,p⟩
    · rw [y];exact w
    refine ⟨o.trans w.1,.inl ⟨p,?_,.inl ⟨z,d.trans_le (v x)⟩⟩⟩
    exact b.trans ((a.dest_band q.left x).trans ((a.hot_band q.left x q e).trans r.2.1.symm))
  intro y
  obtain ⟨x,f⟩ := g.pending y
  rw [f];exact v x

end Use

#print axioms Use.incoming
#print axioms Use.margin_high
end
end YNext.Inside.Language
