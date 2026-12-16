import YNext.Recode

/-! The physical pruning operation is lifted to the marked
positions of an output, including a terminal edit when its old
counterpart has no outstanding link. -/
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
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}


namespace Cut
variable (c : Cut m s d) (t : Use m s k g f) (p : Step B.A (sheet d) k (sheet g) i)
include c t p

theorem land (u : Prune B.A (sheet f) i) :
    ∃ h, sheet h=i ∧ Cut m f h ∧ Moved m d k h := by
  let j := tip B.A (sheet d)
  have q := p.reply
  have l : φ B.A k j≤tip B.A i := (add_right_more _ _ _).trans_eq q.track.tip.symm
  have hs := t.reply.track.icon c.prune.endAt
  have hd := q.track.icon c.prune.last
  have m₀ := t.old _ c.prune.endAt
  by_cases b : hot B.A (sheet d) j
  · have x := u.tail.change.active (q.tipHot.mpr b)
    obtain ⟨h,e,v,y⟩ := new_cut t.legal u p.canonical
      (U:=stamp m f (tip B.A i)) (.inl ⟨x.2,x.1,rfl⟩)
    refine ⟨h,e,v,?_⟩
    intro r a
    have a₀ := q.track.icon a
    have g₀ : listed h (φ B.A k r) := by unfold listed;rw [e];exact a₀.marked
    have x₀ : hot B.A (sheet h) (tip B.A (sheet h)) := by rw [e];exact q.tipHot.mpr b
    rw [v.top x₀ _ g₀,t.old _ (c.prune.sub a),c.top b _ a]
  have j₀ : tip B.A i=φ B.A k j := by rw [q.track.tip,width_cold b,add_zero]
  have n := mt q.tipHot.mp b
  have y : EndCase (sheet f) i (tip B.A i) (stamp m f (tip B.A i)) (stamp m d j) := by
    rw [j₀,m₀]
    rw [j₀] at n
    exact c.last.image hs hd (q.gate.positive q.last) n
  obtain ⟨h,e,v,z⟩ := new_cut t.legal u p.canonical y
  refine ⟨h,e,v,?_⟩
  intro r a
  rcases (c.prune.bounds _ a).eq_or_lt with r₀|r₀
  · rw [e,j₀] at z
    rw [r₀];exact z
  have w : listed h (φ B.A k r) := by unfold listed;rw [e];exact (q.track.icon a).marked
  have m' := (q.gate.strict a q.src.1.stem.top r₀).trans_le l
  rw [v.keep _ w (by rw [e];exact m'),t.old _ (c.prune.sub a),c.keep _ a r₀]

omit c t in
theorem low_bound : φ B.A k (P B.A k)≤tip B.A i :=
  p.reply.out.1.stem.max _ (p.reply.track.icon p.reply.gate.cut).marked

end Cut

#print axioms Cut.land
end
end YNext.Inside.Language
