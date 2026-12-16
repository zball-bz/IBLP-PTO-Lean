import ZThree.LowTurns

/-! Equality of the complete records is forced by equality
of their arithmetic skeleton and active positions and maps.
In particular no choice of the ray table is left. -/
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

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem rays_determined (H : Gauge W K P G) (m : W.has d) (n : W.has s)
    (a : Board t d) (b : Board t s) (e : sheet d=sheet s)
    (r : ∀ i, Arith.Moves.on A (sheet d) i → hot A (sheet d) i → J d i=J s i) :
    ∀ j i, Ray A (sheet d) 0 i j → rayAt d i j=rayAt s i j := by
  refine numeric2 t H (Q:=fun d s j => ∀ i, Ray A (sheet d) 0 i j →
    rayAt d i j=rayAt s i j) m n ?_ ?_
  · lab_form
  intro j ih i y
  have c := a.computed i j y
  have f := b.computed
  unfold Computed at f
  rw [←e] at f
  have g := f i j y
  have h := r _ y.active.1 y.active.2.1
  by_cases p : Arith.Moves.e A (sheet d) j=i
  · rw [c.1 p,g.1 p,h]
  have q := (y.cases a.live.1).resolve_left p
  have l := (a.live.1.link _ y.active.1 y.active.2.1).pLt
  rw [c.2 p,g.2 p,h,ih _ l _ q.2]

theorem Board.det (a : Board t d) (b : Board t s) (H : Gauge W K P G)
    (m : W.has d) (n : W.has s) (e : sheet d=sheet s)
    (p : ∀ i, Arith.Moves.on A (sheet d) i → pos d i=pos s i)
    (r : ∀ i, Arith.Moves.on A (sheet d) i → hot A (sheet d) i → J d i=J s i) : d=s := by
  have q := rays_determined H m n a b e r
  have l := b.labels
  have h := b.arrows
  have y := b.rays
  unfold Positions at l
  unfold Heads at h
  unfold Records at y
  rw [←e] at l h y
  have k := Writes.unique a.labels l p
  have c := Writes.unique a.arrows h fun _ w => r _ w.1 w.2
  have v := Writes.unique a.rays y fun _ w => q _ _ w
  exact a.body.trans ((by rw [e,k,c,v] : board D (sheet d) (Lab.labels d) (Lab.arrows d)
    (Lab.rays d)=board D (sheet s) (Lab.labels s) (Lab.arrows s) (Lab.rays s)).trans b.body.symm)

#print axioms Board.det
end GapStudy.ThreeSort.Local.Obj.Lab
