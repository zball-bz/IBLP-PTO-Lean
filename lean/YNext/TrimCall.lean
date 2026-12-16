import YNext.TrimLegal

/-! The deadline on the supplier follows from the old parent and
its pending destination. This makes the admissibility of a given
supply independent of a later recolouring of the cut point. -/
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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}


theorem Lawful.child_bound (a : Lawful m s)
    (u : Arith.Moves.edge B.A (sheet s) i j) (z : hot B.A (sheet s) i) :
    Bound (stamp m s i) (stamp m s (rho B.A (sheet s) i)) (stamp m s j) := by
  by_cases w : start B.A (sheet s) j
  · exact .inl ((a.edge _ _ u).1 w)
  exact .inr ⟨((a.edge _ _ u).2 w).1,.inr ⟨(a.dest_band u.left z).trans (a.hot_band u.left z u w),
    (a.link _ u.left z).child j u⟩⟩

theorem Offer.bound (p : Offer m s k g) (a : Lawful m s) (b : Lawful m g) :
    Under (stamp m s (P B.A k)) g := by
  have q := a.stem.parent _ p.1.cut p.1.pos
  have w : stamp m g (tip B.A (sheet g))=stamp m s (Arith.Moves.q B.A (sheet s) (P B.A k)) := by
    rw [p.2.1.endAt,p.2.2 _ q.left q.lt]
  refine Under.of_last b (w.trans_lt (a.advance q)) fun z => ?_
  have h := p.2.1.pending.mp z
  have r := (a.route.link _ q.left h).dest a.route
  have u := p.1.old (p.1.hotBelow a.route q.left h q.lt).2
  have y := p.2.2 _ r.1 (r.2.2.2.2.trans q.lt)
  rw [u] at y
  rw [w,p.2.1.dest z,y]
  exact a.child_bound q h

theorem Game.call (a : Game T R) (p : Offer m s k g) (s₀ : Lawful m s) (c : Clear T R g) :
    Call R s k g := ⟨p,(a.read _ _).mpr ⟨p.bound s₀ c.1,c⟩⟩

theorem Cut.offer (c : Cut m s d) (a : Lawful m s) (z : Offer m d k g) : Offer m s k g := by
  refine ⟨c.prune.gate a.route z.1,c.prune.supply a.route z.1 z.2.1,?_⟩
  intro i u l
  have h := l.trans_le (c.prune.bounds _ z.1.cut)
  have p := c.prune.inside u h.le
  exact (z.2.2 _ p l).trans (c.keep _ p h)

theorem Cut.call (c : Cut m s d) (a : Lawful m s) (b : Game T R)
    (q : Call R d k g) : Call R s k g :=
  b.call (c.offer a q.1) a ((b.read _ _).mp q.2).2

theorem Use.blue (d₀ : Use m s k g d) (a : Lawful m s) :
    Blue B.A (sheet s) k (sheet d) := by
  intro i h p z
  have e := a.stem.parent _ h p
  have b := (a.tone h).ne z
  have t := (a.edge _ _ e).2 (fun x => z (a.stem.begins _ h x))
  obtain ⟨_,q,r⟩ := t.beforeOne b
  have x := d₀.reply
  have c := d₀.legal.blue_adjacent (x.track.icon e.left).marked (x.track.icon h).marked
    (x.gate.strict e.left h e.lt) (by rw [d₀.old _ e.left,d₀.old _ h];exact t.1)
    (by rw [d₀.old _ e.left,d₀.old _ h];exact q)
    (by rw [d₀.old _ e.left,d₀.old _ h];exact r) (by rw [d₀.old _ h];exact b)
  exact arc_single _ _ _ _ d₀.legal.stem c

#print axioms Offer.bound
#print axioms Cut.call
#print axioms Use.blue
end
end YNext.Inside.Language
