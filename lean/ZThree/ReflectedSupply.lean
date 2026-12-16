import ZThree.FirstSupply

/-! Simultaneously bringing back all ordinals and full composite
maps needed by one cut. The large marker is not assumed to be
in the range of the reflecting map. -/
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

variable {ψ : Query} {α β z₀ : Obj D}

structure Over (t : History.TrueArithmetic M) (d : Obj D) (k : M.N) (w g β : Obj D) : Prop where
  numeric : ImageSide (digits D t) k (sheet d) (sheet w)
  points : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → i < Arith.Moves.P (digits D t) k →
    MapsTo g (cutAt t d k) β (pos d i) (pos w (Arith.Moves.φ (digits D t) k i))
  graphs : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → i < Arith.Moves.P (digits D t) k →
    hot (digits D t) (sheet d) i → At g (J d i)
      (rayAt w (Arith.Moves.e (digits D t) (sheet d) i) (Arith.Moves.φ (digits D t) k i))

theorem Over.reduce (h : Over t d k w g β)
    (e : Reflection t g (cutAt t d k) β w s) : Aligned t d k s := by
  refine ⟨by erw [e.same];exact h.numeric,?_,?_⟩
  · intro i m t
    exact e.read (h.numeric.low.point _ m t).marked (h.points _ m t)
  intro i m l y
  have p : Ray A (sheet w) (rho A (sheet d) i) (Arith.Moves.e A (sheet d) i)
      (Arith.Moves.φ A k i) := h.numeric.low.relay _ m l y
  exact e.ray _ _ (p.relax (zero_bound _ _)) _ (h.graphs _ m l y)

theorem Over.offer [_root_.Countable M.R] [_root_.Countable M.F]
    (h : Over t d k w g β) (p : Plays t H v θ) (r : Answers t v G θ ψ)
    (m : W.has d) (q : Paint t v d) (j : Gate A k (sheet d))
    (a : Cert v G θ β (cutSlot t d k) w)
    (s : Guide v G θ ψ z₀ (cutAt t d k) β g (cutSlot t d k))
    (y : W.has β) (z : W.has z₀) (o : Admits z₀) :
    ∃ u, Challenge t v G θ d k u := by
  obtain ⟨s,b,d'⟩ := a.reflect p r s y z o
  exact (h.reduce d').offer j p m q b

#print axioms Over.offer
end GapStudy.ThreeSort.Local.Obj.Lab
