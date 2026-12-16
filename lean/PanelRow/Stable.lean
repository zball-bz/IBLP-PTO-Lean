import PanelRow.Formula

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


/-! A work row with a blue centre has its native family reduced to
one member. The reflecting guide is literally unchanged by this
move, even for nonstandard arities and slots. -/
namespace Usable
variable (a0 : Usable t v G θ ψ d R c g)
local notation "I" => pivot A R
local notation "U" => Arith.Moves.slot A (sheet d) (center A R)
include a0

theorem stable_attach (p : Plays t H v θ) (wc : W.has c) (x0 : Cert v G θ c r d)
    (z : exitSlot t d R=r) (l : U≠0) :
    ∃ s, W.has s ∧ Paint t v s ∧ StableRow t v G θ ψ c r g d s ∧
      sheet s=shortStep A (sheet d) R := by
  have h := x0.paint p wc
  have a := a0.1.numeric
  obtain ⟨s,m,k,q,e⟩ := attach_cold p wc x0 (a.silent h.base.live l)
    (a0.1.follows h H (x0.owned H wc) a0.2) (by erw [(a.writes h.base.live).slot_eq];exact z)
  exact ⟨s,m,k,⟨q,R,a0,z,l,e⟩,e⟩

omit a0 in
theorem stable {n : ℕ} (E : Arena W K n) {H : Gauge W K P E.G} [Reports H ψ]
    (a0 : Usable t v E.G θ ψ d R c g) (p : Plays t H v θ) (b : Answers t v E.G θ ψ)
    (wc : W.has c) (x0 : Cert v E.G θ c r d) (z : exitSlot t d R=r) (l : U≠0)
    (up : Workspace v i) (index : Here j) (h : before c i ∨ c=i ∧ mem r j) :
    ∃ s, Cert v E.G θ i j s ∧ Quiet t c r d s ∧ sheet s=shortStep A (sheet d) R := by
  obtain ⟨s,ws,ps,f,m⟩ := a0.stable_attach p wc x0 z l
  refine ⟨s,?_,f.1,m⟩
  refine permit_quiet p up index wc x0 f ws ps h
    (stable_support H v θ wc x0.index (Scope.lower wc a0.2.graph)) ?_ ?_
  · rintro x y q _ _ ⟨f,R,g,z,_,r⟩
    refine ⟨f,?_⟩
    unfold Good
    erw [r,(g.1.numeric.writes (q.paint p wc).base.live).stamp.rows]
    exact g.single E p b wc (z.symm ▸ q)
  rintro x y _ _ py ⟨_,R,a,z,l,r⟩ k u q w got cert
  have y0 := a.1.read got.toPassage H r py q.boundary.gate
  have u' := y0.usable (H:=H) a
  obtain ⟨y',m,h',f',r'⟩ := u'.stable_attach p wc cert (y0.same.2.2.trans z)
    (y0.scan.stable l)
  have a := q.boundary.gate
  have b0 := q.boundary.supply
  erw [r] at a b0
  refine ⟨y',m,h',f',?_⟩
  erw [r,r']
  exact y0.scan.silent_step l a b0 got.low

#print axioms stable
end Usable

end GapStudy.ThreeSort.Local.Obj.Lab
