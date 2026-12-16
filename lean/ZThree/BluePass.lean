import ZThree.BluePath

/-! Every nonterminal centre is cold, so its entire family
consists of one marked row. At the terminal centre we either
eliminate the row or pass through to the next high segment. -/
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
variable [_root_.Countable M.R] [_root_.Countable M.F]
variable {S T : Space D} {ψ : Query} {q k' r' : ℕ}

namespace BlueBridge
variable (E : Arena W K r') {H : Gauge W K P E.G} [Reports H ψ]
    (b0 : BlueBridge v E.G θ ψ S T q)
    (a0 : BlueDeck (digits D t) (sheet d) i₀ (Arith.number (digits D t) q) x₀)
    (p0 : Plays t H v θ) (z0 : Answers t v E.G θ ψ)
include b0 a0 p0 z0
local notation "I" => Arith.number A k'
local notation "L" => preRow A (sheet d) x₀ I
local notation "B" => opening A (sheet d) x₀ I

theorem pass (h0 : k'≤q) (u0 : BlueAt t v E.G θ S T d i₀ x₀ k' s)
    (y : Arith.Moves.slot A B (center A L)≠0) :
    ∃ w, BlueAt t v E.G θ S T d i₀ x₀ (k'+1) w := by
  obtain ⟨g,p,w⟩ := b0.active a0 p0 h0 u0
  have m := b0.higher.present
  obtain ⟨s',c,q0,u⟩ := p.stable E p0 z0 m u0.cert w (by erw [u0.code];exact y)
    b0.higher (tag_mem D (k'+1+1)) (.inr ⟨rfl,(tag_prev _ _).mpr ⟨k'+1,Nat.lt_succ_self _,rfl⟩⟩)
  refine ⟨s',c,?_,u0.band.next (u0.cert.paint p0 m).base q0⟩
  erw [u,u0.code,blue_next,opening,opening,chain_step a0.flight.live.2.2.canonical]

theorem walk (e : Cert v E.G θ (ordinal S) r d)
    (a : pos d i₀=ordinal S) (b : pos d (tip A (sheet d))=ordinal S)
    (l : k'≤q) : ∃ s, BlueAt t v E.G θ S T d i₀ x₀ k' s := by
  induction k' with
  | zero => exact b0.launch a0 p0 e a b
  | succ i ih =>
    obtain ⟨s,h⟩ := ih (Nat.le_of_succ_le l)
    exact b0.pass E a0 p0 z0 (Nat.le_of_succ_le l) h (a0.flight.cool (blue_lt A l))

omit a0 in
theorem complete (e : Cert v E.G θ (ordinal S) r d)
    (g : BSeat A (sheet d) i₀ j₀ (Arith.number A q) x₀)
    (b : pos d (tip A (sheet d))=ordinal S) (a : pos d i₀=ordinal S) :
    E.good x₀ := by
  have f := BlueDeck.closed g
  obtain ⟨s,y⟩ := b0.walk E f p0 z0 e a b (le_refl q)
  obtain ⟨h,w,v⟩ := b0.active f p0 (le_refl q) y
  have h0 := w.single E p0 z0 b0.higher.present (v.symm ▸ y.cert)
  erw [y.code,BlueDeck.final g] at h0
  exact h0

omit a0 in
theorem opening_rows (e : Cert v E.G θ (ordinal S) r d)
    (g : OpenRows A (sheet d) i₀ (Arith.number A q) x₀)
    (b : pos d (tip A (sheet d))=ordinal S) (a : pos d i₀=ordinal S) :
    ∃ s, Cert v E.G θ (ordinal T) (tag D (q+2)) s ∧
      sheet s=opening A (sheet d) x₀ (Arith.number A q+1) ∧
      pos s (tip A (sheet d))=ordinal T ∧ pos s (tip A (sheet s))=ordinal T := by
  have f := BlueDeck.opened g
  obtain ⟨s,y⟩ := b0.walk E f p0 z0 e a b (le_refl q)
  obtain ⟨w,h⟩ := b0.pass E f p0 z0 (le_refl q) y (g.cold_center le_rfl)
  exact ⟨w,h.cert,by erw [h.code,blue_next],h.band.value,h.last p0 b0.higher.present⟩

omit a0 in
theorem sealed_cert (e : Cert v E.G θ (ordinal S) (tag D (q+3)) d)
    (g : BSeat A (sheet d) i₀ j₀ (Arith.number A q) x₀)
    (b : pos d (tip A (sheet d))=ordinal S) (a : pos d i₀=ordinal S)
    (up : Workspace v i) (index : Here j)
    (h : before (ordinal S) i ∨ ordinal S=i ∧ mem (tag D (q+3)) j) :
    ∃ s, Cert v E.G θ i j s ∧ Quiet t (ordinal S) (tag D (q+3)) d s ∧
      sheet s=sealedAt A (sheet d) x₀ :=
  flat_cert p0 b0.old.present e g b a (fun _ _ _ _ => b0.complete E p0 z0) up index h

end BlueBridge

#print axioms BlueBridge.complete
#print axioms BlueBridge.opening_rows
#print axioms BlueBridge.sealed_cert
end GapStudy.ThreeSort.Local.Obj.Lab
