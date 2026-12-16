import ZThree.RequestTravel

/-! Every requested value in the large board passes the test
using the image of the sparse graph. Only the skeleton and the
endpoint flags require the guide to fix number objects. -/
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

theorem used_zero (t : History.TrueArithmetic M) (d : Obj D) : UsedKey t d (top D) :=
  ⟨.inl rfl,.inl rfl⟩

theorem used_flag (a : Board t d) (h : Arith.Moves.on A (sheet d) m) :
    UsedKey t d (address D 0 m) ↔ pos d m=top D := by
  have b : IsKey t (tip A (sheet d)) (address D 0 m) :=
    .inr (.inl ⟨m,a.live.1.stem.max _ h,.inl rfl⟩)
  rw [UsedKey,and_iff_right b]
  unfold address
  erw [fst_pair,snd_pair,digit_num]
  exact ⟨fun q => (q.resolve_left (key_ne _ _)).resolve_left (not_not_intro rfl),
    fun e => .inr (.inr e)⟩

theorem used_pos (a : Board t d) (h : Arith.Moves.on A (sheet d) m) :
    UsedKey t d (address D 1 m) := by
  refine ⟨.inr (.inl ⟨m,a.live.1.stem.max _ h,.inr (.inl rfl)⟩),.inr (.inl ?_)⟩
  unfold address;erw [fst_pair]
  exact fun e => Nat.one_ne_zero (tag_injective D e)

theorem used_line (a : Board t d) (h : Arith.Moves.on A (sheet d) m) :
    UsedKey t d (address D 2 m) := by
  refine ⟨.inr (.inl ⟨m,a.live.1.stem.max _ h,.inr (.inr rfl)⟩),.inr (.inl ?_)⟩
  unfold address;erw [fst_pair]
  exact fun e => (by decide : (2:ℕ)≠0) (tag_injective D e)

theorem used_ray (a : Board t d) (h : Ray A (sheet d) l m n) :
    UsedKey t d (rayKey D m n) := by
  have w := a.live.1.stem
  refine ⟨.inr (.inr ⟨m,n,w.max _ (h.info a.live.1).1,w.max _ h.active.1,rfl⟩),
    .inr (.inl ?_)⟩
  unfold rayKey;erw [fst_pair]
  exact fun e => (by decide : (3:ℕ)≠0) (tag_injective D e)

theorem Queries.correct (q : Queries (W:=W) t d g h) (a : Board t d) (p : Admits z₀)
    (r : Guide v G θ ψ z₀ α β g i) : Report t (Branch.chain h g) d := by
  have f (x : M.N) : At g (natObj D x) (natObj D x) :=
    r.fixes _ (trans (earlier (nat_mem D x)) (earlier p.2))
  have w := q.in_image (y:=natObj D (sheet d)) (used_zero t d)
  erw [parameter_zero] at w
  refine ⟨w (f _),?_,?_,?_,?_⟩
  · intro i l
    refine ⟨fun e => (used_flag a l).mp (q.sends_value r.toSegment e).1,?_⟩
    intro z
    have k := q.in_image (y:=tag D 1) ((used_flag a l).mpr z)
    erw [parameter_flag] at k
    exact k (f _)
  · intro i _ x _ e
    have y := (q.sends_value r.toSegment e).2
    erw [parameter_pos] at y
    exact y.symm
  · intro i _ _ x _ e
    have y := (q.sends_value r.toSegment e).2
    erw [parameter_relay] at y
    exact y.symm
  intro i j _ x _ e
  have y := (q.sends_value r.toSegment e).2
  erw [parameter_ray] at y
  exact y.symm

#print axioms Queries.correct
end GapStudy.ThreeSort.Local.Obj.Lab
