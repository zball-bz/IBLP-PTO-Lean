import YNext.Fan

/-! Exact lower and upper arrows in all the blocks following the
initial three-point widening. Between successive columns, the current
last pair and its guard point to the previous guard. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y : Diagram} {k : Block} {r : Line} {f g F G : ℕ → ℕ}
variable {i j l m n t x y z : ℕ}

namespace Twin
variable (d : Twin X f g n)
local notation "K" => Block.mk X m
local notation "W" => expand X (m+1)
local notation "V" => expand X m

local notation "R" => col X g m
local notation "S" => col X g (m+1)

theorem align (X : Diagram) (g : ℕ→ℕ) (m l : ℕ) :
    Aligned (Block.mk X m) g (col X g (m+1)) 2 (2*(m+1)) l :=
  aligned_insert (by decide : 0<2)

include d

theorem lower (l : 1≤ i) (u : i≤B (m+1)) : Vertical W R S i := by
  rcases Nat.lt_or_ge i (B (m+1)) with b|b
  · have e := d.range m (i:=1) (by omega)
    have t := Vertical.grow d.first (d.stage m) e.1 e.2 (d.grow.slice (by omega))
      (align X g m 1) (j:=i-1) (by rw [more,if_pos rfl];unfold B at b;omega)
    rwa [lift_low (by decide : 1<2),Nat.add_sub_of_le l] at t
  rw [Nat.le_antisymm u b]
  have e := d.range m (i:=2) (by omega)
  have t := Vertical.grow d.blue (d.stage m) e.1 e.2 (d.grow.slice (by omega))
    (align X g m 2) (Nat.zero_le _)
  rwa [lift_high le_rfl,Nat.add_zero,Nat.add_comm 2] at t

theorem upper (l : t<n) :
    Vertical W R (S ∘ skip (m+1) (m+2)) (H (m+1)+t) := by
  have v := d.high t (by omega)
  have u : (g ∘ skip 0 1) (4+t)=g (6+t) := by
    rw [Function.comp_apply,skip,lift_high (by unfold B;omega),show 4+t+2*(1-0)=6+t by omega]
  have e := d.range m (i:=6+t) (by omega)
  rw [←u] at e
  have link : Together 0 1 0 (m+1) (m+1) :=
    ⟨by decide,fun _ => ⟨le_rfl,rfl⟩,fun a b => (a.ne' b).elim⟩
  have tgt : Aligned K (g ∘ skip 0 1) (S ∘ skip (m+1) (m+2)) 2 (2*(m+1)) (4+t) := by
    have q := aligned_skip (l:=4+t) link (align X g m (skip 0 1 (4+t)))
    rw [Nat.zero_add,show 1+(m+1)=m+2 by omega] at q
    exact q
  have a := Vertical.grow v (d.stage m) e.1 e.2 (d.grow.slice (by omega)) tgt (Nat.zero_le _)
  rw [lift_high (by omega),Nat.add_zero,show 4+t+2*(m+1)=H (m+1)+t by unfold H B;omega] at a
  exact a

theorem guard_copy (l : B (m+1)< i) (u : i≤B (m+2)+1) :
    (line W (S i)).pivot=R (B (m+1)+1) := by
  let j := i-2*(m+1)
  have a : 3≤j := by unfold B at l;unfold j;omega
  have b : j≤5 := by unfold B at u;unfold j;omega
  have t : i=liftAt 2 (2*(m+1)) j := by rw [lift_high (by omega)];unfold j;omega
  have p := d.range m (i:=j) (by omega)
  have q : ((K).row (g j)).pivot=f 3 := d.guard j a b
  rw [t,mark]
  change (line (out K) ((K).φ (g j))).pivot=_
  rw [Exact.forward_pivot (d.stage m) p.1 p.2,q,←d.before m 3 (by omega),lift_high (by decide)]
  congr 1
  unfold B;omega

theorem top_copy (t : ℕ) (l : t≤n) :
    (line W (S (H (m+2)+t))).pivot=R (H (m+1)+t) := by
  have w := (d.high t (by omega)).pivot
  rw [Function.comp_apply,skip,lift_high (by unfold B;omega),
    show 4+t+2*(1-0)=6+t by omega] at w
  have e := d.range m (i:=6+t) (by omega)
  have t' : H (m+2)+t=liftAt 2 (2*(m+1)) (6+t) := by rw [lift_high (by omega)];unfold H B;omega
  rw [t',mark]
  change (line (out K) ((K).φ (g (6+t)))).pivot=_
  rw [Exact.forward_pivot (d.stage m) e.1 e.2]
  have a : ((K).row (g (6+t))).pivot=f (4+t) := w
  rw [a,←d.before m (4+t) (by omega),lift_high (by omega)]
  congr 1
  unfold H B;omega

#print axioms lower
#print axioms upper
end Twin
end YNext.Band
