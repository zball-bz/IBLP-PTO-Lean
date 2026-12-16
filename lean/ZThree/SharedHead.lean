import ZThree.ProjectedWin

/-! Even an open ray at the final address is preserved when
its full set of outputs survives. Earlier addresses have the
same outgoing graphs. -/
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

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Shared.head (g : Shared t d s n) (p : Paint t v d) (q : Board t s)
    (H : Gauge W K P G) (a : W.has d) (b : W.has s)
    (r : Ray A (sheet d) l m n) (k : Ray A (sheet s) x₀ m n)
    (e : Arith.Moves.e A (sheet s) n=Arith.Moves.e A (sheet d) n)
    (f : Arith.Moves.p A (sheet s) n=Arith.Moves.p A (sheet d) n)
    (z : Sub (J s n) (J d n)) (o : Outputs (rayAt d m n) (J s n)) :
    rayAt s m n=rayAt d m n := by
  have u := p.base.live.1.link _ r.active.1 r.active.2.1
  have h := (p.relay _ r.active.1 r.active.2.1).toSegment
  have w : Bare (J s n) := fun _ y => h.bare _ (z _ y)
  by_cases i : Arith.Moves.e A (sheet d) n=m
  · erw [p.base.one_ray r i] at o ⊢
    erw [q.one_ray k (e.trans i)]
    exact o.exact h w z
  have v' := g.ray p.base q H a b ((r.cases p.base.live.1).resolve_left i).2 u.pLt
  erw [p.base.long_ray r i] at o ⊢
  erw [q.long_ray k (fun a => i (e.symm.trans a)),f,←v']
  exact o.composite h z

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem identical_prune (p : Board t d) : Prune A (sheet d) (sheet d) :=
  ⟨rfl,⟨fun _ _ _ => rfl,fun _ _ => Iff.rfl,fun _ _ => Identical.refl ..⟩,
    p.live.1.stem.top,p.live.1.stem.max,
    ⟨.inl ⟨rfl,Iff.rfl⟩,fun h => ⟨h,(p.live.1.link _ p.live.1.stem.top h).stack⟩⟩⟩

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem smaller_outputs {x : Obj D} (d' : Outputs d g) (l : Limited x d) :
    Outputs d (prune x g) := by
  intro i j e
  obtain ⟨k,p⟩ := d' e
  exact ⟨k,at_prune.mpr ⟨l e,p⟩⟩

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem copy_bound (g : Obj D) : Limited g g := fun _ _ p => p.bounds.2

theorem Board.range_split (v' : Board t d) (H : Gauge W K P G) (a : W.has d)
    (p : Ray A (sheet d) l m n) (q : Ray A (sheet d) i₀ y₀ n) (z : m ≤ y₀) :
    Outputs (rayAt d m n) (rayAt d y₀ n) := by
  rcases z.eq_or_lt with rfl|z
  · exact .refl _
  have e := p.split v'.live.1 q z
  erw [v'.join H a e q]
  exact chain_outputs _ _

#print axioms Shared.head
#print axioms Board.range_split
end GapStudy.ThreeSort.Local.Obj.Lab
