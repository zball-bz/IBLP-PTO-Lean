import ZThree.TrimActual

/-! Supplying a challenge from a board whose low labels and
composites already match. First project to the supply path, then
enforce the pending-graph bound without losing a request. -/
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


structure Aligned (t : History.TrueArithmetic M) (d : Obj D) (k : M.N) (w : Obj D) : Prop where
  numeric : ImageSide (digits D t) k (sheet d) (sheet w)
  points : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → i < Arith.Moves.P (digits D t) k →
    pos w (Arith.Moves.φ (digits D t) k i)=pos d i
  graphs : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → i < Arith.Moves.P (digits D t) k →
    hot (digits D t) (sheet d) i →
    rayAt w (Arith.Moves.e (digits D t) (sheet d) i) (Arith.Moves.φ (digits D t) k i)=J d i

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Retain.ray (e : Retain t d s) (H : Gauge W K P G) (p : Paint t v d)
    (q : Board t s) (a : W.has d) (b : W.has s) (m' : Ray A (sheet d) l m n)
    (n' : Ray A (sheet s) x₀ m n) : rayAt s m n=rayAt d m n := by
  have f := e.recognized.shared.symm
  rcases (e.numeric.bounds _ n'.active.1).eq_or_lt with rfl|l
  · have j := e.maps _ n'.active.1 n'.active.2.1
    refine f.head p q H a b m' n' (e.recognized.center _) (e.recognized.pivot _) ?_ ?_
    · erw [j];exact .refl _
    erw [j];exact p.base.outputs m'
  exact (f.ray p.base q H a b m' l).symm

theorem Aligned.offer (b : Aligned t d k w) (a : Gate A k (sheet d)) (p : Plays t H v θ)
    (m : W.has d) (q : Paint t v d)
    (e : Cert v G θ (cutAt t d k) (cutSlot t d k) w) :
    ∃ u, Challenge t v G θ d k u := by
  have z := Scope.lower m (q.base.pos_lt a.cut)
  have y := e.paint p z
  have g := b.numeric.supply a q.base.live.1 y.base.live.1
  obtain ⟨u,h,j,f⟩ := e.retain p z g.smaller g.canonical g.icon
  have s : Supply A k (sheet d) (sheet u) := by erw [j];exact g.supply
  have l : Proposal t d k u := by
    refine ⟨a,s,?_,?_⟩
    · intro i v w
      exact (f.places _ (s.low.point i v w).marked).trans (b.points _ v w)
    intro i v k' l
    have g := b.numeric.low.relay _ v k' l
    have a := s.low.relay _ v k' l
    exact (f.ray H y (h.paint p z).base (e.owned H z) (h.owned H z) g a).trans
      (b.graphs _ v k' l)
  exact l.permit q m p h

#print axioms Aligned.offer
end GapStudy.ThreeSort.Local.Obj.Lab
