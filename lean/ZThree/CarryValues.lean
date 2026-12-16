import ZThree.CarryFirst

/-! A column of an expanded closed ray is evaluated by its
old composite, with the same numerical offset all the way
through the intervening hot edges. -/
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
namespace Travel
variable (p : Travel t v d k w) (H : Gauge W K P G)
include p H

theorem column (h : Ray A (sheet d) m m n) (l : base A k ≤ m)
    (a : 0 < j₀) (s : j₀ ≤ midLen A k (sheet d) (sheet w) m) :
    At (rayAt d m n) (pos w (part A k (sheet d) (sheet w) m j₀))
      (pos w (Arith.Moves.φ A k n+j₀)) := by
  let R := fun (d w b : Obj D) (n : (A).N) =>
    ∀ m j, Ray A (sheet d) m m n → base A (digit b) ≤ m →
      0 < j → j ≤ midLen A (digit b) (sheet d) (sheet w) m →
      At (rayAt d m n) (pos w (part A (digit b) (sheet d) (sheet w) m j))
        (pos w (Arith.Moves.φ A (digit b) n+j))
  have q := numeric3 t H (Q:=R) p.old p.present (Scope.down H.numbers.omega (nat_mem D k))
    (by unfold R;lab_form)
  dsimp only [R] at q
  erw [digit_num D k] at q
  refine q ?_ n m j₀ h l a s
  intro b ih y j r f g t'
  have d := p.numeric
  obtain ⟨u,v,_⟩ := r.active
  have e := d.src.1.link _ u v
  have z := d.rayWidth r f
  have y' := ((p.columns b u z.1 v _ (t'.trans_eq z.2.symm)).1 g).2.2
  rw [d.toSide u z.1 v] at y'
  rcases r.cases d.src.1 with w|⟨_,r'⟩
  · erw [w] at y'
    erw [p.entry.base.one_ray r w]
    exact y'
  have s := d.rayWidth r' f
  erw [d.partEq e.source s.1 (t'.trans_eq s.2.symm)] at y'
  erw [p.entry.base.more_ray u v r']
  exact at_chain.mpr ⟨_,ih _ e.pLt _ _ r' f g t',y'⟩

end Travel
#print axioms Travel.column
end GapStudy.ThreeSort.Local.Obj.Lab
