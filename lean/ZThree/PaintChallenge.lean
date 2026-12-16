import ZThree.PhysicalGame

/-! The local top of the supplier is the actual cut position.
The surrounding display may or may not already show it as the
external endpoint. Both cases use the same transition. -/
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

variable {v : Generic W K P} {θ : Query} {c r f l : Obj D}
    {k : (digits D t).N} {z' : Obj D}

theorem expose_twice (y c z : Obj D) :
    replaceAt (top D) c (replaceAt (top D) y z)=replaceAt (top D) (replaceAt (top D) c y) z := by
  by_cases a : z=top D
  · rw [a,replaced,replaced]
  rw [retained a,retained a,retained a]

theorem tag_twice {x y : Obj D} (a : before x y ∨ x=y)
    (b : before y c ∨ y=c) (m : x≠top D) :
    replaceAt (top D) (replaceAt c (top D) y) (replaceAt y (top D) x) =
      replaceAt c (top D) x := by
  rcases a with q|rfl
  · have l : x≠y := fun e => irrefl _ (e ▸ q)
    have z : before x c := b.elim (trans q) (fun e => e ▸ q)
    rw [retained l,retained m,retained (show x≠c from fun e => irrefl _ (e ▸ z))]
  rw [replaced,replaced]

theorem Paint.cut_stored (p : Paint t v d) (k' : Gate A k (sheet d)) (c : Obj D) :
    cutAt t (display c d) k=replaceAt c (top D) (cutAt t d k) :=
  p.base.relabel _ _ k'.cut

theorem Paint.cut_actual (p : Paint t v d) (k' : Gate A k (sheet d)) (c : Obj D) :
    replaceAt (top D) c (cutAt t (display c d) k)=cutAt t d k := by
  rw [p.cut_stored k']
  exact Lab.roundtrip (p.actual k'.cut)

@[simp] theorem cutSlot_same : cutSlot t (rebase c f d) k=cutSlot t d k := by
  unfold cutSlot;rw [rebase_sheet]

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Challenge.render (q : Challenge t v G θ d k u) (e : Plays t H v θ)
    (p : Paint t v d) (w : W.has d) (l : RoomFor t c r d) :
    Requested t v G θ c (display c d) k (display (cutAt t d k) u) := by
  have a := q.boundary
  have y := q.paint p.base w e
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [rebase_sheet];exact a.gate
  · rw [rebase_sheet,rebase_sheet];exact a.supply
  · erw [rebase_sheet]
    intro i h b
    have z := (a.supply.low.point i h b).marked
    have v := y.base.relabel (cutAt t d k) (top D) z
    erw [v,a.points i h b,p.base.relabel c (top D) h,p.cut_stored a.gate]
    exact tag_twice (p.nonlater H w h a.gate.cut b.le) (l.upper a.gate.cut) (p.actual h)
  · erw [rebase_sheet]
    intro i h b j
    erw [rebase_ray,rebase_J]
    exact a.graphs _ h b j
  · erw [rebase_sheet,rebase_sheet,rebase_J,rebase_J]
    exact a.limited
  rw [p.cut_actual a.gate,cutSlot_same]
  exact (q.cell p.base w e).marking

#print axioms Challenge.render
end GapStudy.ThreeSort.Local.Obj.Lab
