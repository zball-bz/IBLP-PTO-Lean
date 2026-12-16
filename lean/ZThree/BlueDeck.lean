import ZThree.BlueBand

/-! Common numerical data of complete and open blue stairs.
Only the pivots are charged against the external budget. -/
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

structure BlueDeck (U : Arith.World) (s a m x : U.N) : Prop where
  mark : Arith.Moves.on U s a
  movable : Arith.Moves.slot U s (tip U s)≠0
  flight : BlueFlight U (promoted U s 0) x m
  first : ∀ i, i≤m → minPt U (preRow U s x i)=a
  prior : ∀ i, i≤m → pivot U (preRow U s x i)<tip U s
  cost : ∀ i, i≤m → Arith.Moves.slot U (opening U s x i) (pivot U (preRow U s x i))=i+1

variable {S T : Space D} {ψ : Query} {q : ℕ}

namespace BlueDeck
variable {U : Arith.World} {s0 a0 m0 x0 u0 : U.N}

theorem opened (e : OpenRows U s0 a0 m0 x0) : BlueDeck U s0 a0 m0 x0 :=
  ⟨e.anchor.marked,e.movable,e.flight,e.first,fun i l => (e.flight.edges _ l).lt.trans
    (e.old i l), fun _ l => e.pivot_cost l⟩

theorem closed (e : BSeat U s0 a0 u0 m0 x0) : BlueDeck U s0 a0 m0 x0 := by
  refine ⟨e.stair.firstEdge.left,e.high,e.flight,?_,?_,fun _ l => e.pivotSlot l⟩
  · intro i b
    rw [preRow,e.reading.line_eq]
    exact (stair_geometry _ _ _ _ _ _ _ e.live.1.stem e.stair b).2.2.2.2.1
  intro i b
  rw [preRow,e.reading.line_eq]
  exact e.stair.before e.live.1.stem b

theorem full (e : BSeat U s0 a0 u0 m0 x0) : raw U (opening U s0 x0 (m0+1))=x0 := by
  apply scene_closed e.flight.scene
  rw [e.reading.facts.rows,e.stair.length,nxt,←add_assoc,add_right_comm]

theorem final (e : BSeat U s0 a0 u0 m0 x0) :
    Arith.Moves.append U (raw U (opening U s0 x0 m0)) (preRow U s0 x0 m0)=x0 := by
  have p := full e
  rw [opening,chain_line e.flight.live.2.2.canonical] at p
  exact p
end BlueDeck

structure BlueBridge (v : Generic W K P) (G : Obj D) (θ ψ : Query)
    (S T : Space D) (q : ℕ) : Prop where
  old : Workspace v (ordinal S)
  higher : Workspace v (ordinal T)
  gap : S<T
  offer : ∀ i, i≤q → v.mirror G θ ψ S T id (tag D (i+1))

theorem Stations.blue {f : ℕ → Space D} {r h : ℕ} (h0 : Stations H θ ψ r f)
    (v : Generic W K P) (e : q+1≤r) : BlueBridge v G θ ψ (f h) (f (h+1)) q :=
  ⟨⟨h0.present _,v.pos_fixed (.inr (h0.high _))⟩,
    ⟨h0.present _,v.pos_fixed (.inr (h0.high _))⟩,
    h0.strict _ _ (Nat.lt_succ_self _),
    fun _ t => h0.horizontal _ _ (Nat.lt_succ_self _) _ ((Nat.succ_le_succ t).trans e) v⟩

theorem BlueBridge.guide (y : BlueBridge v G θ ψ S T q) {i : ℕ} (h : i≤q) :
    ∃ g, Guide v G θ ψ (ordinal S) (ordinal S) (ordinal T) g (tag D (i+1)) := by
  obtain ⟨g,k,_⟩ := Branch.horizontal (Space.le_refl S) y.gap y.old.selected y.higher.selected (y.offer _ h)
  exact ⟨g,k⟩

theorem blue_le (U : Arith.World) {i j : ℕ} (h : i≤j) :
    Arith.number U i ≤ Arith.number U j := (Nat.cast_le (α:=U.N)).mpr h

theorem blue_lt (U : Arith.World) {i j : ℕ} (h : i<j) :
    Arith.number U i < Arith.number U j := (Nat.cast_lt (α:=U.N)).mpr h

theorem blue_next (U : Arith.World) (i : ℕ) :
    Arith.number U (i+1)=Arith.number U i+1 := (Arith.Moves.add_one U _).symm

#print axioms BlueBridge.guide
#print axioms BlueDeck.final
end GapStudy.ThreeSort.Local.Obj.Lab
