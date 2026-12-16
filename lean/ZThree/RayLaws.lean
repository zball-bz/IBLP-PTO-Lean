import ZThree.Arrange

/-! Algebra of the actual composed graph entries. All rays are
nonempty. Their map does not depend on the numerical threshold
used to certify the pivot chase. -/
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


theorem Board.one_ray (p : Board t d) (h : Ray A (sheet d) l m n)
    (e : Arith.Moves.e A (sheet d) n=m) : rayAt d m n=J d n :=
  (p.computed _ _ (h.relax (zero_bound A l))).1 e

theorem Board.long_ray (p : Board t d) (h : Ray A (sheet d) l m n)
    (e : Arith.Moves.e A (sheet d) n≠m) :
    rayAt d m n=Branch.chain (rayAt d m (Arith.Moves.p A (sheet d) n)) (J d n) :=
  (p.computed _ _ (h.relax (zero_bound A l))).2 e

theorem Board.more_ray (p : Board t d) (a : Arith.Moves.on A (sheet d) n)
    (b : hot A (sheet d) n)
    (h : Ray A (sheet d) l m (Arith.Moves.p A (sheet d) n)) :
    rayAt d m n=Branch.chain (rayAt d m (Arith.Moves.p A (sheet d) n)) (J d n) := by
  have e := p.live.1.link _ a b
  have u := h.relax (zero_bound A l)
  exact p.long_ray (.more a b (zero_bound A _) u)
    (((h.info p.live.1).2.2.2.2.trans e.source.lt).ne')

theorem Board.sole (p : Board t d) (a : Arith.Moves.on A (sheet d) n)
    (b : hot A (sheet d) n) : rayAt d (Arith.Moves.e A (sheet d) n) n=J d n :=
  p.one_ray (.one a b (zero_bound A _) rfl) rfl

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Board.join (p : Board t d) (H : Gauge W K P G) (q : W.has d)
    (e : Ray A (sheet d) i₀ x₀ (Arith.Moves.q A (sheet d) y₀))
    (h : Ray A (sheet d) j₀ y₀ b₀) :
    rayAt d x₀ b₀=Branch.chain (rayAt d x₀ (Arith.Moves.q A (sheet d) y₀)) (rayAt d y₀ b₀) := by
  have d' : ∀ b x y, Ray A (sheet d) 0 x (Arith.Moves.q A (sheet d) y) →
      Ray A (sheet d) 0 y b →
      rayAt d x b=Branch.chain (rayAt d x (Arith.Moves.q A (sheet d) y)) (rayAt d y b) := by
    refine numeric1 t H (Q:=fun d b => ∀ x y, Ray A (sheet d) 0 x (Arith.Moves.q A (sheet d) y) →
      Ray A (sheet d) 0 y b → rayAt d x b=
        Branch.chain (rayAt d x (Arith.Moves.q A (sheet d) y)) (rayAt d y b)) q ?_ ?_
    · lab_form
    intro b ih x y a k
    have u := p.live.1.link _ k.active.1 k.active.2.1
    by_cases v : Arith.Moves.e A (sheet d) b=y
    · subst y
      rw [p.sole k.active.1 k.active.2.1,u.source.qeq]
      rw [u.source.qeq] at a
      exact p.more_ray k.active.1 k.active.2.1 a
    have z := ((k.cases p.live.1).resolve_left v).2
    have t := a.join z p.live.1
    erw [p.more_ray k.active.1 k.active.2.1 t,p.long_ray k v,
      ih _ u.pLt _ _ a z,chain_assoc]
  exact d' _ _ _ (e.relax (zero_bound _ _)) (h.relax (zero_bound _ _))

#print axioms Board.join
end GapStudy.ThreeSort.Local.Obj.Lab
