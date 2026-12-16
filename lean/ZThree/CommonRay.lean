import ZThree.RayMaps
import PanelTack.Head

/-! The literal numerical supplier is a physical prefix of
each reply. The graph field along any ray whose head belongs to
that prefix is therefore already computed in the supplier. -/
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

theorem supply_front (B : Arith.World) :
    ∀ d k u w, Step B d k u w → initial B (raw B u) (raw B w) := by
  apply Arith.transfer (P:=fun B => ∀ d k u w, Step B d k u w →
    initial B (raw B u) (raw B w))
  · route_form
  intro d k u w h
  have s := (real_block h.reply.gate).toSetUp
  have l := h.reply.src.1.stem.bounded _ h.reply.gate.cut
  rw [le_std,P_std,Arith.size_std] at l
  have r := s.prior le_rfl (Nat.le.step l)
  rw [s.before] at r
  rw [h.supply.raw,Q_std,initial,Arith.take_std,Arith.size_std,History.diagram_encode,
    raw_moved h.reply.track]
  exact congrArg Encodable.encode (List.prefix_iff_eq_take.mp r).symm

omit [OrderedBasis D] in
theorem step_agrees {s k u w : (A).N} (h : Step A s k u w) :
    Arith.Moves.Agrees A u w (Arith.Moves.φ A k (Arith.Moves.P A k)) := by
  refine ⟨?_,h.low⟩
  intro i v l
  rw [h.reply.gate.main,←h.supply.raw] at l
  exact (initial_facts A _ _ (supply_front A _ _ _ _ h)).2.2 i v (Arith.Moves.lt_succ.mp l)

structure Shared (t : History.TrueArithmetic M) (d s : Obj D) (n : M.N) : Prop where
  numeric : Arith.Moves.Agrees (digits D t) (sheet d) (sheet s) n
  maps : ∀ i : (digits D t).N, i < n → Arith.Moves.on (digits D t) (sheet d) i →
    hot (digits D t) (sheet d) i → J d i=J s i

theorem Shared.symm (q : Shared t d s n) : Shared t s d n := by
  refine ⟨q.numeric.symm,?_⟩
  intro i l a h
  have m := (q.numeric.before _ l).symm
  exact (q.maps _ l (m.on.mp a) ((m.hot a).mp h)).symm

theorem Result.common (e : Result t v d k u w) :
    Shared t u w (Arith.Moves.φ A k (Arith.Moves.P A k)) := by
  refine ⟨step_agrees e.step,?_⟩
  intro i b m h
  have c := e.step.low i b
  exact ((e.copy _ b (c.on.mp m)).2 ((c.hot m).mp h)).symm

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Shared.ray (u : Shared t d s n) (a : Board t d) (b : Board t s)
    (H : Gauge W K P G) (m : W.has d) (p : W.has s)
    (h : Ray A (sheet d) l y₀ b₀) (q : b₀ < n) :
    rayAt d y₀ b₀=rayAt s y₀ b₀ := by
  have c : ∀ j : (A).N, j < n → ∀ i, Ray A (sheet d) 0 i j →
      rayAt d i j=rayAt s i j := by
    let Q := fun (d s k : Obj D) (j : (A).N) => j < digit k → ∀ i, Ray A (sheet d) 0 i j →
      rayAt d i j=rayAt s i j
    have e := numeric3 t H (Q:=Q) m p (Scope.down H.numbers.omega (nat_mem D n))
      (by unfold Q;lab_form)
    dsimp only [Q] at e
    erw [digit_num D n] at e
    refine e ?_
    intro j ih l i h
    have f := u.numeric.ray a.live.1 h l
    have z := a.live.1.link _ h.active.1 h.active.2.1
    have r := u.numeric.rows j ((zero_bound _ _).trans_lt z.pLt) l
    have z' := u.maps _ l h.active.1 h.active.2.1
    by_cases y : Arith.Moves.e A (sheet d) j=i
    · have k : Arith.Moves.e A (sheet s) j=i := by
        unfold Arith.Moves.e;erw [←r];exact y
      rw [a.one_ray h y,b.one_ray f k,z']
    have k : Arith.Moves.e A (sheet s) j≠i := by
      unfold Arith.Moves.e;erw [←r];exact y
    have v := ih _ z.pLt (z.pLt.trans l) _ ((h.cases a.live.1).resolve_left y).2
    rw [a.long_ray h y,b.long_ray f k,z',v]
    unfold Arith.Moves.p;erw [r]
  exact c _ q _ (h.relax (zero_bound _ _))

#print axioms Result.common
#print axioms Shared.ray
end GapStudy.ThreeSort.Local.Obj.Lab
