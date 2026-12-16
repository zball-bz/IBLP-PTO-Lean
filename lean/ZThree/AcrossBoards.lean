import ZThree.AcrossFields

/-! Passing from the critical stage through the computed
collapsed stage, including all ordinary slot requests and all
necessary interior restrictions. -/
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

variable {B : Space D} {ψ : Query} {δ γ : Obj D}

structure Lifted (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D)
    (θ ψ : Query) (B : Space D) (d s δ γ g : Obj D) : Prop where
  low : before δ γ
  small : before γ (ordinal K)
  critical : At g δ (ordinal K)
  reach : Branch.Reach v G θ ψ δ δ γ (ordinal B) g
  same : sheet s=sheet d
  top : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    (pos s i=γ ↔ pos d i=ordinal B)
  image : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    before (pos d i) (ordinal B) → At g (pos s i) (pos d i)

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Cert.lifted (p : Plays t H v θ) (m : v.Enough G θ [ψ])
    (h : W.has (ordinal B)) (e : High W K (ordinal B))
    (w : Cert v G θ (ordinal B) r d) :
    ∃ δ γ g s, Cert v G θ γ r s ∧ Lifted t v G θ ψ B d s δ γ g := by
  have k := H.force.data.toWorking.omega_lt
  have z := (ordinal_ord K).1 _ k _ (nat_mem D D.B.zero)
  have u := (w.literal p h)
  obtain ⟨U,_,l,c,v',y,g,q,a,r⟩ := Branch.crossing m (.head _) h e H.numbers.zero
    (H.force.data.toWorking.small z) (fun _ f => (nat_zero _ f).elim) u.marking
  let x := U.f (display (ordinal B) d)
  have m' : Win v G θ (ordinal U.B) _ x := ⟨U.matchUp.upper,y⟩
  have h' := m'.actual
  have b := (u.visible p).board
  have s := (m'.visible p).board
  have i := m'.marking.inside
  have eq := U.inv.undo U.matchUp.toCondensed v'
  have ns := (Crossing.first_fields U b.body s.body i eq).1
  have old := (w.paint p h)
  have new := h'.paint p U.matchUp.upper
  have j : sheet (actualCode (ordinal U.B) x)=sheet d := by
    erw [rebase_sheet,ns,rebase_sheet]
  refine ⟨_,_,_,_,h',earlier (ordinal_lt.mpr U.matchUp.ltB),
    earlier (ordinal_lt.mpr U.matchUp.smallB),a,r,j,?_,?_⟩
  · intro n f
    have b := Crossing.display_top U c b s i eq (n:=n) (by erw [rebase_sheet];exact f)
    have z := new.display_pos (c:=ordinal U.B) (j.symm ▸ f)
    erw [s.encode m'.before] at z
    exact z.symm.trans (b.trans (old.display_pos f))
  intro n f y
  have g' := Crossing.positions U c b s i eq (n:=n) (by erw [rebase_sheet];exact f)
  erw [old.display_old f y] at g'
  have l : pos x n≠top D := fun k => old.actual f <| by
    rw [←g',k];exact U.omega_fix (nat_mem _ _)
  have t : Arith.Moves.on A (sheet x) n := by erw [ns,rebase_sheet];exact f
  erw [s.relabel (top D) (ordinal U.B) t,retained l]
  exact q.read.mpr ⟨(mem_level _ _).mpr (i.before (s.pos_lt t)),g'⟩

#print axioms Cert.lifted
end GapStudy.ThreeSort.Local.Obj.Lab
