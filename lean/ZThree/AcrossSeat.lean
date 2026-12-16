import ZThree.AcrossBoards
import PanelStair.Blue

/-! Reading an A-seat after the vertical reflection. The old
last exit is raised back to the first uncountable position.
Every earlier position of the resulting board is strictly below
the small domain of the one crossing graph. -/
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
variable {B : Space D} {ψ : Query} {δ γ : Obj D}

structure Climb (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D)
    (θ ψ : Query) (b d s : Obj D) (a u : M.N) (δ γ g : Obj D) : Prop where
  code : sheet s=promoted (digits D t) (sheet d) 1
  endAt : tip (digits D t) (sheet s)=tip (digits D t) (sheet d)
  high : W.has b
  bound : W.has γ
  table : W.has g
  low : before δ γ
  small : before γ (ordinal K)
  critical : At g δ (ordinal K)
  reach : Branch.Reach v G θ ψ δ δ γ b g
  base : pos s a=δ
  first : pos s u=δ
  stop : pos s (tip (digits D t) (sheet s))=ordinal K
  earlier : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    i < tip (digits D t) (sheet d) → before (pos s i) γ ∧ At g (pos s i) (pos d i)

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem climb (p : Plays t H v θ) (m : v.Enough G θ [ψ])
    (h : W.has (ordinal B)) (e : High W K (ordinal B))
    (w : Cert v G θ (ordinal B) (tag D 1) d)
    (a : ASeat A (sheet d) i₀ j₀ n x₀)
    (b : pos d (tip A (sheet d))=ordinal B) (k : pos d i₀=ordinal K) :
    ∃ δ γ g s, Cert v G θ (ordinal K) (tag D 1) s ∧
      Climb t v G θ ψ (ordinal B) d s i₀ j₀ δ γ g := by
  obtain ⟨δ,γ,g,x,y,f⟩ := w.lifted p m h e
  have o := H.force.data.first.1
  have g' := f.reach.root.base
  have u := Scope.lower o f.small
  have q := a.live.1.stem.top
  have j := f.same
  have v' : pos x (tip A (sheet x))=γ := by
    erw [j];exact (f.top _ q).mpr b
  have c : Arith.Moves.slot A (sheet x) (tip A (sheet x))=0 := by erw [j];exact a.last
  obtain ⟨s,z,l⟩ := y.promote p u ⟨o,v.pos_fixed (.inl rfl)⟩ 1
    (.inr ⟨(pos_one A).ne',c,.inr (by erw [v'];exact f.small)⟩)
  have d' := w.paint p h
  have β : ∀ i, Arith.Moves.on A (sheet d) i → i < tip A (sheet d) →
      before (pos s i) γ ∧ At g (pos s i) (pos d i) := by
    intro i t b'
    have k := d'.fresh H (w.owned H h) t q b' a.last
    erw [b] at k
    have l' := l.fold.recognized.below (m:=i) (by erw [j];exact t)
      (by erw [l.final,j];exact b')
    have m' := f.image _ t k
    erw [l']
    exact ⟨g'.dom m',m'⟩
  have p' := a.stair.firstEdge
  have f' := a.stair.less a.live.1.stem
  have r := (β _ p'.left (p'.lt.trans f')).2
  have s' := (β _ p'.right f').2
  have u' := (d'.sorted _ _ p').2 (fun t => (pos_one A).ne' (a.one.symm.trans t))
  erw [k] at r
  erw [←u',k] at s'
  exact ⟨δ,γ,g,s,z,by erw [l.code,j];rfl,by erw [l.final,j],
    h,u,Scope.lower h g'.graph,f.low,f.small,f.critical,f.reach,
    map_inj g'.toSegment r f.critical,map_inj g'.toSegment s' f.critical,l.pos,β⟩

#print axioms climb
end GapStudy.ThreeSort.Local.Obj.Lab
