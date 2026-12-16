import ZThree.RowPairing

/-! Simultaneous return of open composite maps at the low
side of a usable row. The first new child contributes a restricted
large map. The lower ray takes its values precisely in the
domain of that restriction. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D}
    
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}
variable {R : (digits D t).N} {ψ : Query}
local notation "BL" => Arith.Moves.block A (sheet d) R n
local notation "PI" => pivot A R
local notation "MN" => minPt A R
namespace PairedRow
variable (p : PairedRow t v G θ ψ d R c g) (X : Paint t v d) (H : Gauge W K P G)
    (u : W.has d) (q : Prior t d R n w)
    (a : Gate (digits D t) (Arith.Moves.block (digits D t) (sheet d) R n) (sheet d))
    (Y : Paint t v w) (b : W.has w)
include p X H u q a Y b
variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem relay (h : Arith.Moves.on A (sheet d) m) (l : m < PI)
    (z : hot A (sheet d) m) :
    At g (J d m) (rayAt w (Arith.Moves.e A (sheet d) m) (Arith.Moves.φ A BL m)) := by
  have v := p.numeric
  have r := X.base.live.1
  obtain ⟨j,e,k⟩ := r.stem.before h v.cut l
  have hot' := (r.next _ _ e z).2
  rcases lt_or_ge m MN with y|y
  · have m' := r.stem.between e v.first y
    have o := X.bound_map H u e z v.first m'
    erw [a.old (i:=m) (by erw [blockBase v.literal];exact y),
      q.fixed_graph X.base v.literal h l y z]
    exact p.guide.fixes _ o.1
  erw [v.site a h y l]
  have g' := (v.red m j e y k hot').2
  obtain ⟨w',e',r',m'⟩ := q.first_map H X Y u b e g' (p.relays m j e y k hot')
  have prior := q.numeric.early v.literal h l z
  have c := q.open_graph X.base v.literal h l z
  have cut := a.hotBelow r h z (by erw [blockP v.literal];exact l)
  erw [blockBase v.literal] at cut
  have g₀ := r.link _ h z
  have src := X.fresh H u g₀.source.right v.first cut.1 v.zero
  have held := X.bound_map H u e z v.cut k
  have image := p.guide.transports _ _ src held.1 (X.relay _ h z).toSegment
  have bound := Y.ray_out prior e'
  erw [←e'.qeq] at prior c
  erw [Y.base.join H b prior r',m',e'.qeq,chain_initial _ bound,←e'.qeq,c]
  exact image

theorem over : Over t d BL w g c := by
  refine ⟨p.numeric.side X.base.live.1 Y.base.live.1 q.numeric a X.base.live,?_,?_⟩
  · intro i h l
    erw [blockP p.numeric.literal] at l
    exact p.point X H u q a h l
  intro i h l z
  erw [blockP p.numeric.literal] at l
  exact p.relay X H u q a Y b h l z

end PairedRow
#print axioms PairedRow.over
end GapStudy.ThreeSort.Local.Obj.Lab
