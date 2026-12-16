import PanelFlight.Rise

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
    {i₀ j₀ k m n l b₀ y₀ x₀ R S V : (digits D t).N}

variable {ψ : Query} {δ β γ : Obj D}


/-! All new maps and positions, indexed by the actual addresses
of the numerical series. The initial board is kept unchanged. -/
noncomputable abbrev series := Arith.Moves.chain

structure SequenceAt (t : History.TrueArithmetic M) (d : Obj D) (V n : M.N)
    (h s : Obj D) : Prop where
  code : sheet s=series (digits D t) (sheet d) V n
  kept : Along t d s
  points : ∀ i : (digits D t).N, i<n →
    let r := laterRow (digits D t) (sheet d) V i
    let l := nxt (digits D t) (sheet d)+i
    Arith.Moves.on (digits D t) (sheet s) l ∧
    At h (pos d (pivot (digits D t) r)) (pos s l) ∧
      (hot (digits D t) (sheet s) l → J s l=Branch.trim (pos d (center (digits D t) r)) h)

namespace SequenceAt
local notation "F" => laterRow A (sheet d) V
local notation "N" => nxt A (sheet d)

theorem first : SequenceAt t d V (0 : (A).N) h d := by
  refine ⟨(chain_zero A (sheet d) V).symm,Along.refl _,?_⟩
  intro i l
  exact ((zero_bound A i).not_gt l).elim

variable (e0 : SequenceAt t d V n h s)
include e0

theorem address (p : Board t d) : nxt A (sheet s)=N+n := by
  erw [e0.code];exact chain_at p.live.2.2.canonical V n

theorem next (p : Board t d) (f : Board t s)
    (e : edge A (sheet d) (pivot A (F n)) (center A (F n)))
    (m : At h (pos s (pivot A (F n))) c)
    (g : Insert t s (F n) c (Branch.trim (pos s (center A (F n))) h) w) :
    SequenceAt t d V (n+1) h w := by
  have q := e0.address p
  have b := g.joined
  refine ⟨?_,e0.kept.trans b.along p (le_self_add.trans_eq q.symm),?_⟩
  · erw [g.code,e0.code]
    exact (chain_step p.live.2.2.canonical V n).symm
  intro i a
  dsimp only
  rcases (Arith.Moves.lt_succ.mp a).eq_or_lt with rfl|l
  · erw [←q,g.place,←e0.kept.positions _ e.left,←e0.kept.positions _ e.right]
    exact ⟨b.numeric.last.right,m,g.link⟩
  obtain ⟨z,x,y⟩ := e0.points _ l
  have d0 := b.numeric.node f.live.1.stem z
  erw [b.positions _ z]
  refine ⟨d0.on.mp z,x,?_⟩
  intro u
  have a := (d0.hot z).mpr u
  exact (b.relays _ z a).trans (y a)

#print axioms next
end SequenceAt

end GapStudy.ThreeSort.Local.Obj.Lab
