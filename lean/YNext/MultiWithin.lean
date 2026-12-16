import YNext.MultiRepeat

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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}


namespace Lawful
variable (a : Lawful m s)
include a

theorem middle (u : listed s i) (v : listed s j) (w : listed s k) (p : i<k) (q : k<j)
    (e : Adj (stamp m s i) (stamp m s j)) (c : (stamp m s j).slot=0) :
    (stamp m s k).owner=(stamp m s j).owner ∧ (stamp m s k).fee<(stamp m s j).fee ∧
      Allows (stamp m s j).owner (stamp m s k).digit := by
  have h := a.strict u w p
  have y := a.strict w v q
  have d := le_antisymm (Moment.owner_le h.le) ((Moment.owner_le y.le).trans_eq e.1.symm)
  have l := d.symm.trans e.1
  refine ⟨l,?_,l ▸ a.valid w⟩
  have g := ((Moment.lt_fee _ _).mp y).resolve_left l.not_lt
  exact g.2.resolve_right (fun t => (Fin.not_lt_zero _) (t.2.trans_eq c))

end Lawful

namespace Use
variable (a : Use m s k g d)
include a

theorem interior (v : Lawful m s) (t : Ray B.A (sheet s) r r i)
    (p : 0<j) (l : j≤midLen B.A k (sheet s) (sheet d) r) :
    let W := stamp m d (part B.A k (sheet s) (sheet d) r j)
    W.owner=(stamp m s r).owner ∧ W.fee<(stamp m s r).fee ∧
      Allows (stamp m s r).owner W.digit := by

  have h := t.incoming v.route
  have z := a.reply.arc h.right (t.info v.route).2.1
  have e := z.strict a.legal.stem p (l.trans (add_right_more _ _ _))
  rw [at_zero] at e
  have u := (v.edge _ _ h).2 (v.inside t)
  have m₀ := (v.tone h.right).zero.mpr (t.info v.route).2.2.1
  have q := a.legal.middle (a.reply.track.icon h.left).marked (a.reply.track.icon h.right).marked
    (z.marked (j:=j) (l.trans (add_right_more _ _ _))) e (z.atLt a.legal.stem l)
    (by rw [a.old _ h.left,a.old _ h.right];exact u) (by rw [a.old _ h.right];exact m₀)
  rw [a.old _ h.right] at q
  exact q

theorem raised (v : Lawful m s) (u : listed s i) (l : P B.A k≤ i)
    (p : 0<j) (w : j≤width B.A k (sheet s) (sheet d) i) :
    let W := stamp m d (φ B.A k i+j)
    let Z := stamp m s (rho B.A (sheet s) i)
    hot B.A (sheet s) i ∧ W.owner=(stamp m s i).owner ∧ Allows Z.owner W.digit ∧
      W.fee<Z.fee := by
  have z : hot B.A (sheet s) i :=
    Classical.byContradiction fun h => p.not_ge (w.trans_eq (width_cold h))
  have c := a.put _ u l z _ p w
  have b := a.interior v (v.route.link _ u z).stack p (w.trans_eq (width_hot z))

  exact ⟨z,c.1,c.2.2.1.symm ▸ b.2.2,
    (Moment.same_fee.mpr ⟨c.2.1,c.2.2.1⟩).trans_lt b.2.1⟩

end Use

theorem Bound.below (c : Bound U V W) (o : L.owner=U.owner)
    (b : Allows V.owner L.digit) (d : L.fee<V.fee) : L<W := by
  rcases c with h|⟨p,t⟩
  · exact Moment.early_owner (o.trans_lt h)
  exact Moment.cheap (o.trans p) (t L b d)

theorem Use.deadline (a : Use m s k g d) (v : Lawful m s) (t : Under U s) : Under U d := by
  have w := a.reply.track.tip
  have e : stamp m d (tip B.A (sheet d))<U ∧
      (stamp m d (tip B.A (sheet d))).owner=(stamp m s (tip B.A (sheet s))).owner := by
    rw [w]
    rcases (zero_bound B.A (width B.A k (sheet s) (sheet d) (tip B.A (sheet s)))).eq_or_lt
      with q|q
    · rw [←q,add_zero,a.old _ v.stem.top]
      exact ⟨t.limit v,rfl⟩
    obtain ⟨z,r,f,l⟩ := a.raised v v.stem.top a.reply.last q le_rfl
    exact ⟨(t.2 z).below r f l,r⟩
  refine Under.of_last a.legal e.1 fun f => ?_
  have b := a.reply.tipHot.mp f
  rw [a.reply.tipRho b,a.old _ ((v.route.link _ v.stem.top b).dest v.route).1,Bound,e.2]
  exact t.2 b

#print axioms Use.raised
#print axioms Use.deadline
end
end YNext.Inside.Language.Multi
