import ZThree.BlueDeck

/-! A finite external walk over the marked opening. The physical
rows, the preceding trial history, and all its receipts can still
be internally nonstandard. -/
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

open Terms
variable {S T : Space D} {ψ : Query} {q k' : ℕ}

structure BlueAt (t : History.TrueArithmetic M) (v : Generic W K P)
    (G : Obj D) (θ : Query) (S T : Space D) (d : Obj D) (a x : M.N) (i : ℕ) (s : Obj D) : Prop where
  cert : Cert v G θ (ordinal T) (tag D (i+1)) s
  code : sheet s=opening (digits D t) (sheet d) x (Arith.number (digits D t) i)
  band : BlueBand t s a (tip (digits D t) (sheet d)) (ordinal S) (ordinal T)

variable [_root_.Countable M.R] [_root_.Countable M.F]

namespace BlueBridge
variable (b0 : BlueBridge v G θ ψ S T q)
    (a0 : BlueDeck (digits D t) (sheet d) i₀ (Arith.number (digits D t) q) x₀)
    (p0 : Plays t H v θ)
include b0 a0 p0

theorem launch (e : Cert v G θ (ordinal S) r d)
    (a : pos d i₀=ordinal S) (b : pos d (tip A (sheet d))=ordinal S) :
    ∃ s, BlueAt t v G θ S T d i₀ x₀ 0 s := by
  obtain ⟨s,z,g⟩ := e.promote p0 b0.old.present b0.higher 0 (.inl
    ⟨a0.movable,by erw [b];exact earlier (ordinal_lt.mpr b0.gap)⟩)
  refine ⟨s,z,?_,g.band p0 b0.old.present e a0.mark a⟩
  change sheet s=Arith.Moves.chain A (promoted A (sheet d) 0) x₀ 0
  erw [chain_zero]
  exact g.code

local notation "I" => Arith.number A k'
local notation "L" => preRow A (sheet d) x₀ I
local notation "B" => opening A (sheet d) x₀ I

theorem active (h0 : k'≤q) (u0 : BlueAt t v G θ S T d i₀ x₀ k' s) :
    ∃ g, Usable t v G θ ψ s L (ordinal T) g ∧ exitSlot t s L=tag D (k'+1) := by
  have l := blue_le A h0
  obtain ⟨g,y⟩ := b0.guide h0
  have w : Arith.Moves.Work A (sheet s) L := by
    erw [u0.code];exact (a0.flight.stage l).2
  have e := a0.first _ l
  have b := a0.prior _ l
  have h := b0.higher.present
  have x := u0.cert
  have y0 := u0.band.label w e b H (x.paint p0 h) (x.owned H h) (x.room p0 h) g
  have f : exitSlot t s L=tag D (k'+1) := by
    unfold exitSlot
    erw [u0.code,a0.cost _ l,Arith.Moves.add_one]
    rfl
  obtain ⟨f0,f1⟩ := u0.band.anchors w e b
  exact ⟨g,⟨y0,by erw [f,f0,f1];exact y⟩,f⟩

end BlueBridge
theorem BlueAt.last (e : BlueAt t v G θ S T d i₀ x₀ k' s)
    (p : Plays t H v θ) (w : W.has (ordinal T)) : pos s (tip A (sheet s))=ordinal T :=
  let h := e.cert.paint p w
  h.final_band H (e.cert.owned H w) (e.cert.room p w) e.band.split e.band.value
    h.base.live.1.stem.top (h.base.live.1.stem.max _ e.band.split)

#print axioms BlueBridge.active
end GapStudy.ThreeSort.Local.Obj.Lab
