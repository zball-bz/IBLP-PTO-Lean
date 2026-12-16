import ZThree.LongChoice
import PanelTack.Easy

/-! The previous whole block exposes exactly the numerical
cut needed for the next copy of the three-point row. Every
strictly earlier requested position and link survives the
chosen horizontal change. -/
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


omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem long_labels (p : ThreeWay A (sheet d) R) (a : Paint t v d)
    (z : pos d OLD=c) : pos d PI=c ∧ pos d MN=c := by
  have u := p.edge
  have l := (a.sorted _ _ u).2 (fun h => (pos_one A).ne' (p.one.symm.trans h))
  erw [p.endAt] at z
  exact ⟨z,l.trans z⟩

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Prior.prev_tip (q : Prior t d R n w) (p : ThreeWay A (sheet d) R)
    (e : Literal A R) : pos w (tip A (sheet w))=pos d PI := by
  have v := q.numeric.last e (fun h => (p.cold h).elim)
  erw [v,p.endAt]
  exact q.point p.edge.right

theorem Boost.supports (b : Boost t w s c (flag A (sheet d) MN))
    (q : Prior t d R n w) (p : ThreeWay A (sheet d) R)
    (e : Literal A R) (H : Gauge W K P G) (h : Gate A BL (sheet d))
    (m : W.has d) (x : Paint t v d) (y : Board t w) (z : pos d OLD=c)
    (a : RoomFor t c r d) : SuppliesBoard t d BL s := by
  have f := x.base.live.1
  have t₀ := p.old_below f e q.numeric y.live.1
  have l := p.supply f e h q.numeric x.base.live
  have r' : Supply A BL (sheet d) (sheet s) := by erw [b.code];exact l
  have min := (long_labels p x z).2
  have y' := p.image_tip e h q.numeric
  refine ⟨h,r',?_,?_,?_⟩
  · intro i j m'
    erw [blockP e] at m'
    rcases (f.stem.tight _ _ _ p.edge j m').eq_or_lt with t|l
    · subst i
      erw [←y',←b.final,b.last,min]
    have g := x.fresh H m j p.edge.left l (p.slots f)
    erw [min] at g
    have q' := q.fixed_value e j l
    have v := b.pins _ (q.numeric.low e j l).marked (l.trans t₀) (q'.symm ▸ g)
    erw [h.old (i:=i) (by erw [blockBase e];exact l),v,q']
  · intro i j m' hot'
    erw [blockP e] at m'
    have k := f.stem.tight _ _ _ p.edge j m'
    have l := lt_of_le_of_ne k (fun d => p.innerCold f (d ▸ hot'))
    have g := q.numeric.early e j m' hot'
    erw [q.numeric.fixed e l] at g
    have u := q.fixed_graph x.base e j m' l hot'
    have v := b.rays _ _ (g.relax (zero_bound _ _)) (l.trans t₀)
      (u.symm ▸ (a.arrows i j hot').1)
    erw [h.old (i:=i) (by erw [blockBase e];exact l),v,u]
  intro q
  have t' := r'.pending.mp q
  erw [blockP e,p.edge.qeq] at t'
  exact (p.innerCold f t').elim

#print axioms Boost.supports
end GapStudy.ThreeSort.Local.Obj.Lab
