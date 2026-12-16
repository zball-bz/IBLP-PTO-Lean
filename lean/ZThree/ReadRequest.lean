import ZThree.RequestProof

/-! What a successful reflected request says about every active
coordinate, including open composites. -/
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
variable {z₀ α β : Obj D} {ψ : Query}

structure Mirrors (t : History.TrueArithmetic M) (g d s : Obj D) : Prop where
  same : sheet s=sheet d
  flags : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    (pos s i=top D ↔ pos d i=top D)
  pin : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → ∀ x, At g x (pos d i) → pos s i=x
  line : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → hot (digits D t) (sheet d) i →
    ∀ x, At g x (J d i) → J s i=x
  ray : ∀ i j, Ray (digits D t) (sheet d) 0 i j →
    ∀ x, At g x (rayAt d i j) → rayAt s i j=x

theorem Queries.mirrored (q : Queries (W:=W) t d g h)
    (a : Board t d) (p : Admits z₀) (r : Guide v G θ ψ z₀ α β g i)
    (f : Report t h s) : Mirrors t g d s := by
  have c (x : M.N) : At g (natObj D x) (natObj D x) :=
    r.fixes _ (trans (earlier (nat_mem _ _)) (earlier p.2))
  have j := (q.lookup.mp f.skeleton).2
  erw [parameter_zero] at j
  have e := nat_inj D (r.unique (c _) j)
  obtain ⟨m,l,w,b,y⟩ := f
  rw [e] at l w b y
  refine ⟨e,?_,?_,?_,?_⟩
  · intro i n
    refine (l i n).symm.trans ?_
    erw [q.lookup,parameter_flag,used_flag a n]
    exact and_iff_left (c _)
  · intro i n x j
    have r := q.lookup (x:=address D 1 i) (y:=x)
    erw [parameter_pos] at r
    have g := r.mpr ⟨used_pos a n,j⟩
    exact (w i n x g.bounds.2 g).symm
  · intro i n h x j
    have r := q.lookup (x:=address D 2 i) (y:=x)
    erw [parameter_relay] at r
    have g := r.mpr ⟨used_line a n,j⟩
    exact (b i n h x g.bounds.2 g).symm
  intro i j n x l
  have r := q.lookup (x:=rayKey D i j) (y:=x)
  erw [parameter_ray] at r
  have g := r.mpr ⟨used_ray a n,l⟩
  exact (y i j n x g.bounds.2 g).symm

#print axioms Queries.mirrored
end GapStudy.ThreeSort.Local.Obj.Lab
