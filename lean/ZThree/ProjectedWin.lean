import ZThree.ProjectedEnd

/-! The complete projection argument. It applies to the actual
winning cells and preserves the full physical table. -/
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

theorem Fold.answer (f : Fold t d s) (p : Plays t H v θ) (m : W.has c)
    (g : Cert v G θ c r d) (x : W.has s) (a : Paint t v s)
    (q : Challenge t v G θ s k u) :
    ∃ y z, Cert v G θ c r y ∧ W.has z ∧ Result t v s k u z ∧ Fold t y z := by
  have b := g.paint p m
  have h := g.owned H m
  have e := f.ask b h a.base x p q
  obtain ⟨w,r',k'⟩ := g.reply e p m
  have o := r'.travel e p b h (k'.owned H m)
  have d' := f.numeric.back r'.step q.boundary.gate (o.blue H)
  have z : Backing t v d s k u w (Prune.projected A k (sheet s) (sheet w)) :=
    ⟨o,f,a,x,d'⟩
  obtain ⟨y,l⟩ := z.obtain_reply H
  exact ⟨w,y,k',l.present,l.outcome z H r'.copy,l.sub⟩

theorem Cert.fold {c' r' : Obj D}
    (g : Cert v G θ c r d) (p : Plays t H v θ) (m : W.has c)
    (f : Fold t d s) (x : W.has s) (a : Paint t v s)
    (b : Workspace v c') (j : Here r') (y : RoomFor t c' r' s) :
    Cert v G θ c' r' s := by
  refine project p b j m g f x a y (fold_support t H v) ?_ ?_
  · intro d s f h
    unfold Good
    rw [f.numeric.raw]
    exact h
  intro d s g x a _ f k u q
  exact f.answer p m g x a q

theorem fold_material (g : Cert v G θ c r d) (p : Plays t H v θ) (m : W.has c)
    (x : W.has s) (q : W.has h) (f : Prune A (sheet d) n) (z : Normalize A n)
    (b : CanChange t d n s) (j : v.position s) (u : SafeTail t d n h) :
    ∃ w, W.has w ∧ Spelled t d n s h w ∧ Paint t v w ∧ Fold t d w ∧
      ∀ c' r', Workspace v c' → Here r' → RoomFor t c' r' w → Cert v G θ c' r' w := by
  obtain ⟨w,k,r,a,e⟩ := material H (g.owned H m) (g.paint p m) x q f z b j u
  exact ⟨w,k,r,a,e,fun _ _ => g.fold p m e k a⟩

#print axioms Fold.answer
#print axioms Cert.fold
end GapStudy.ThreeSort.Local.Obj.Lab
