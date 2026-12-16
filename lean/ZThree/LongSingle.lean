import ZThree.LongPrior

/-! Actual three-point elimination. The low case uses slot two
only below the critical position. The high case needs just slot
one between consecutive high positions. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D}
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
open Terms
local notation "EL" => Arith.Moves.slot A (sheet d)
local notation "OLD" => tip A (sheet d)
variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem three_single {j : ℕ} (E : Arena W K j) {H : Gauge W K P E.G}
    (p : Plays t H v θ) (f : Answers t v E.G θ ψ) (h : W.has c)
    (a : Cert v E.G θ c (tag D 2) d) (e : ThreeWay A (sheet d) R)
    (u : Usual A (sheet d) R) (z : pos d OLD=c)
    (choice : LongOption v E.G θ ψ c) :
    E.good (Arith.Moves.append A (raw A (sheet d)) R) := by
  have x := a.paint p h
  have y := (long_labels e x z).1
  refine single_row E p h a ?_
  intro m n w prior old
  have g := u.gate x.base.live m n
  have b := prior.prev_tip e u.literal
  obtain ⟨s,q,k⟩ := choice.boost p f old h (b.trans y)
    (e.high_slot u.literal prior.numeric) (flag A (sheet d) MN)
  refine ⟨s,k.supports prior e u.literal H g (a.owned H h) x
    (old.paint p h).base z (a.room p h),?_⟩
  unfold cutAt cutSlot nextBlock
  erw [blockP u.literal,y,e.one]
  exact q

theorem long_single {j : ℕ} (E : Arena W K j) {H : Gauge W K P E.G}
    (p : Plays t H v θ) (f : Answers t v E.G θ ψ) (h : W.has c)
    (a : Cert v E.G θ c (tag D 2) d) (e : Arith.Moves.Triple A (sheet d) m)
    (z : pos d OLD=c) (choice : LongOption v E.G θ ψ c) :
    E.good (Arith.Moves.append A (raw A (sheet d)) (threeRow A (sheet d) m)) :=
  three_single E p f h a (threeWay e.edge e.slot e.cold)
    (three_usual e.live.1 e.edge e.slot e.reach) z choice

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Stations.long {r : ℕ} {f : ℕ → Space D} (h : Stations H θ ψ (r+1) f)
    (v : Generic W K P) (j : ℕ) : LongOption v G θ ψ (ordinal (f j)) :=
  .inr ⟨_,_,rfl,h.strict _ _ (Nat.lt_succ_self j),
    ⟨h.present _,v.pos_fixed (.inr (h.high _))⟩,
    h.horizontal _ _ (Nat.lt_succ_self _) 1 (by omega) v⟩

#print axioms long_single
#print axioms Stations.long
end GapStudy.ThreeSort.Local.Obj.Lab
