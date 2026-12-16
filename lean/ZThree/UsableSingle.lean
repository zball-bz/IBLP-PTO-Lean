import ZThree.RowRelay

/-! Elimination of an actual usable complex row at arbitrary
internal block numbers, using exactly one reflection at the slot
of the pivot. -/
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
variable {R : (digits D t).N} {ψ : Query}
local notation "BL" => Arith.Moves.block A (sheet d) R n
local notation "PI" => pivot A R
local notation "MN" => minPt A R


variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem PairedRow.supply (p : PairedRow t v G θ ψ d R c g)
    (e : Plays t H v θ) (b : Answers t v G θ ψ) (h : W.has c)
    (q : Cert v G θ c (exitSlot t d R) d)
    (j : Prior t d R n w) (a : Cert v G θ c (exitSlot t d R) w) :
    ∃ u, Challenge t v G θ d (nextBlock t d R n) u := by
  have x := q.paint e h
  have y := a.paint e h
  have u := q.owned H h
  have z := a.owned H h
  have l := p.numeric
  have k := (l.usual x.base.live.1).gate x.base.live l.pos n
  have f := p.over x H u j k y z
  have o := x.base.pos_lt l.first
  have c' := (x.selected _ l.first).allowed
  have r : cutAt t d BL=pos d PI := by unfold cutAt;erw [blockP l.literal]
  have m : cutSlot t d BL=exitSlot t d R := by unfold cutSlot exitSlot;erw [blockP l.literal]
  exact f.offer e b u x k (m.symm ▸ a)
    (by erw [r,m];exact p.guide) h (Scope.lower u o) c'

theorem PairedRow.single {j : ℕ} (E : Arena W K j) {H : Gauge W K P E.G}
    (p : PairedRow t v E.G θ ψ d R c g)
    (e : Plays t H v θ) (b : Answers t v E.G θ ψ) (h : W.has c)
    (q : Cert v E.G θ c (exitSlot t d R) d) :
    E.good (Arith.Moves.append A (raw A (sheet d)) R) :=
  single_row E e h q (fun _ _ _ m a => p.supply e b h q m a)

#print axioms PairedRow.single
end GapStudy.ThreeSort.Local.Obj.Lab
