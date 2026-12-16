import YNext.Land

/-! Projection of update labels. In the warm case the retained
destination is allowed to be strictly earlier than the old one.
The relay lemma supplies the values at exactly this new destination. -/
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


variable {x y z : Y→B.N} 

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}


namespace Cut
variable (c : Cut m s d) (t : Use m s k g f) (p : Step B.A (sheet d) k (sheet g) (sheet h))
    (v : Cut m f h)

include t p v
theorem copied : Copies m k g h := by
  intro i e b
  rw [v.keep _ b (e.trans_le (low_bound p))]
  exact t.low i e (v.prune.sub b)

include c
omit t in
theorem inserted (b : listed d i) (l : P B.A k≤ i) (z : hot B.A (sheet d) i)
    (w : j≤width B.A k (sheet d) (sheet h) i) :
    stamp m h (φ B.A k i+j)=stamp m f (φ B.A k i+j) := by
  have a := p.reply.track.present b l w
  rcases (c.prune.bounds _ b).eq_or_lt with e|e
  · have u := p.reply.tipHot.mpr (e ▸ z)
    exact v.top u _ a
  have r := p.reply
  have y := (add_le_add_right (w.trans (r.track.distance b l)) (φ B.A k i)).trans_lt
    (r.gate.disjoint l e)
  exact v.keep _ a (y.trans_le ((add_right_more _ _ _).trans_eq r.track.tip.symm))

theorem fill (a : Lawful m s) : Fill m d k h := by
  intro i b l z j j₀ w
  have o := (c.old_hot a b z).2
  have e := Ray.info o a.route
  have u : midLen B.A k (sheet d) (sheet h) (rho B.A (sheet d) i)=
      midLen B.A k (sheet s) (sheet f) (rho B.A (sheet d) i) := by
    unfold midLen mid Arith.Moves.q
    rw [c.prune.raw,v.prune.raw]
  have w' := w.trans_eq ((width_hot z).trans u)
  have m₀ : base B.A k≤rho B.A (sheet d) i :=
    le_of_not_gt fun r => j₀.not_ge (w'.trans_eq (t.reply.narrow e.1 e.2.1 r))
  have y := t.ray o m₀ j₀ w'
  rw [c.inserted p v b l z w,(c.change b).active z]
  let x := rho B.A (sheet d) i
  have q : part B.A k (sheet d) (sheet h) x j=part B.A k (sheet s) (sheet f) x j := by
    unfold Arith.Moves.part mid Arith.Moves.q
    rw [c.prune.raw,v.prune.raw]
  have d₀ := (c.lawful a).route
  have n := (d₀.link _ b z).dest d₀
  have s₀ := p.reply.arc n.1 n.2.1
  have a₀ := s₀.marked (j:=j) ((w.trans_eq (width_hot z)).trans (add_right_more _ _ _))
  have before := (p.reply.part_before n.1 n.2.1 (w.trans_eq (width_hot z))).trans
    (p.reply.gate.strict n.1 b n.2.2.2.2)
  have cap := p.reply.out.1.stem.max _ (p.reply.track.icon b).marked
  rw [v.keep (part B.A k (sheet d) (sheet h) x j) a₀ (before.trans_le cap),q]
  exact y

omit p v in
theorem extend (a : Lawful m s) (u : Gate B.A k (sheet d)) :
    ∃ h, Use m d k g h ∧ Cut m f h := by
  have z := c.prune.back t.step u (t.blue a)
  obtain ⟨h,y,b,w⟩ := c.land t z.step z.smaller
  have q : Step B.A (sheet d) k (sheet g) (sheet h) := by rw [y];exact z.step
  exact ⟨h,⟨q,b.lawful t.legal,copied t q b,w,c.fill t q b a⟩,b⟩

end Cut

#print axioms Cut.fill
#print axioms Cut.extend
end
end YNext.Inside.Language
