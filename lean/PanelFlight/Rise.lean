import PanelFlight.Pilot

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
    {i₀ j₀ k m n l b₀ y₀ x₀ R S V : (digits D t).N}

variable {ψ : Query} {δ β γ : Obj D}

variable [_root_.Countable M.R] [_root_.Countable M.F]


/-! Transport the first-step statement to a usable next member. -/
namespace Pilot
variable (a0 : Pilot t v G θ ψ d R c γ β h)
local notation "I" => pivot A R
local notation "Y" => center A R
local notation "U" => pos d I
local notation "Z" => pos d Y
local notation "L" => Branch.trim Z h
include a0

theorem advance (p : Plays t H v θ) (w : W.has β)
    (n : NextRow A R S (nxt A (sheet d))) (q : Arith.Moves.Work A (sheet s) S)
    (m : At h Z i) (b : Cert v G θ i (centerSlot t d R) s) (a : Insert t d R c L s) :
    Pilot t v G θ ψ s S i γ β h := by
  have wc := Scope.lower w a0.bound
  have wi := Scope.lower w (a0.route.root.retained.bound m)
  have d0 := a0.pay.paint p wc
  have s0 := b.paint p wi
  have n0 := a0.color.numeric
  have t0 := n0.central.right
  obtain ⟨r,z⟩ := a0.row d0 m
  have h0 : pos s (pivot A S)=Z :=
    (congrArg _ n.pivot_eq).trans (a.joined.positions _ t0)
  refine ⟨?_,by erw [h0];exact m,?_,?_⟩
  · erw [h0]
    apply a0.color.advance a H (a0.pay.owned H wc) (b.owned H wi) d0 s0.base n q
    · exact (trim_mono_left (a0.raised d0).symm).symm
    · rcases a0.raised d0 with e|e
      · exact .inr ⟨e,a0.route.root.base.unique a0.map (by erw [e];exact m)⟩
      exact .inl (at_trim.mpr ⟨e,a0.map⟩)
    exact z.toSegment
  · erw [h0,n.left,a.joined.positions _ n0.first]
    exact r
  unfold exitSlot
  erw [n.pivot_eq,←(a.joined.numeric.node d0.base.live.1.stem t0).slot t0]
  exact b

#print axioms advance
end Pilot

end GapStudy.ThreeSort.Local.Obj.Lab
