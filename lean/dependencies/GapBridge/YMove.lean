import GapBridge.YCertificate

/-!
# Coordinate formulas for payments on the first two rows

For a payment on row 1 whose base block stays above its initial value,
the whole block is repeated with one additive shift per copy.
At every seam the new row 1 parent is literally the old parent's parent.
-/
namespace OneY.YCertificate
open Numeric
variable {s : ZeroY.Expr} {k j x y n r i p b : Nat}

abbrev line (s : ZeroY.Expr) (r : Nat) := rows (base s).row r
abbrev par (s : ZeroY.Expr) (r : Nat) := (line s r).forest.parent
abbrev val (s : ZeroY.Expr) (r : Nat) := (line s r).value

theorem edge_at (h : BadAt (base s) 0 j x y) (len : s.values.length-1=x)
    (hi : i < x + n*(x-y)) (r : Nat) :
    par (expand s n) r i = (badAtTerminalContext (base s) h).parent r i := by
  subst x
  have bound : i < (expandValues s.values s.legal n).length := by
    rw [expandValues_of_badRoot _ _ _ (root_of_bad h), reconstructedValues_length]
    exact hi
  have q := expandValues_parent_of_badRoot _ _ _ (root_of_bad h) 0 r bound
  rw [expandedMountain_active] at q
  exact q

theorem val_at (h : BadAt (base s) 0 j x y) (len : s.values.length-1=x)
    (hi : i < x + n*(x-y)) (hr : j ≤ r) :
    val (expand s n) r i = val s r (orig x y i) := by
  subst x
  let a := base s
  have q := (expandValues_layers_of_badRoot _ _ n (root_of_bad h) 0).rows r
  have endq : val (expand s n) r i =
      (rows (lowerTowerBase (base s) h 0) r).value i := q.1 _ hi
  rw [endq, lowerTowerBase_active, badAtTerminalBase_rows]
  exact badAtTerminal_value_above (base s) h hr i

theorem before_at (s : ZeroY.Expr) (n : Nat) {x : Nat} (lt : i < x)
    (len : s.values.length-1=x) (r : Nat) :
    val (expand s n) r i = val s r i ∧ par (expand s n) r i = par s r i := by
  subst x
  have f := (PairPTO.Native.word_agrees (s:=expand s n) (t:=s)
    (x:=s.values.length-1) (fun _ hc => expandValues_prefix _ _ _ hc)).rows r
  exact ⟨f.1 _ lt, f.2 _ lt⟩

theorem orig_at (hy : y ≤ i) (hi : i < x) (b : Nat) :
    orig x y (i+b*(x-y)) = i := by
  unfold orig
  have add : i + b*(x-y) - y = i-y+b*(x-y) := by omega
  rw [if_neg (by omega),add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  omega

theorem root_value (h : BadAt (base s) 0 j x y) (len : s.values.length-1=x)
    (hb : b ≤ n) (hr : j ≤ r) :
    val (expand s n) r (y+b*(x-y)) = val s r y := by
  have lt : y < x := (line s j).forest.parent_left h.1
  have le := Nat.mul_le_mul_right (x-y) hb
  rw [val_at h len (by omega) hr,orig_at (Nat.le_refl y) lt]

theorem root_parent (h : BadAt (base s) 0 j x y) (len : s.values.length-1=x)
    (hb : b ≤ n) (hr : j ≤ r) :
    par (expand s n) r (y+b*(x-y)) = par s r y := by
  have lt : y < x := (line s j).forest.parent_left h.1
  have le := Nat.mul_le_mul_right (x-y) hb
  rw [edge_at h len (by omega)]
  exact (badAtTerminalContext (base s) h).parent_root_copy_high hr b

theorem copy_parent (h : BadAt (base s) 0 j x y) (len : s.values.length-1=x)
    (hb : b ≤ n) (hy : y < i) (hi : i < x) (r : Nat) :
    par (expand s n) r (i+b*(x-y)) =
      (par s r i).map (fun p => if p < y then p else p+b*(x-y)) := by
  have le := Nat.mul_le_mul_right (x-y) hb
  rw [edge_at h len (by omega)]
  let F := badAtTerminalContext (base s) h
  have g := F.parent_encode (s:=i) hy (Nat.le_of_lt hi) b r
  rw [if_neg (fun t => (Nat.ne_of_lt hi) t.1)] at g
  exact g

theorem diff (h : par s 0 i = some p) : val s 1 i = val s 0 i - val s 0 p := by
  change (base s).row.forest.parent i = some p at h
  change (base s).row.difference i = _
  unfold Row.difference
  rw [h]
  rfl

theorem costep (h : BadAt (base s) 0 1 x y) (len : s.values.length-1=x)
    (_hb : b ≤ n) (hy : y < i) (hi : i ≤ x) (bd : i+b*(x-y)<x+n*(x-y))
    (e : par s 0 i = some p) (yp : y ≤ p) :
    val (expand s n) 0 (i+b*(x-y)) =
      val (expand s n) 0 (p+b*(x-y)) + val (expand s n) 1 (i+b*(x-y)) := by
  have link : par (expand s n) 0 (i+b*(x-y)) = some (p+b*(x-y)) := by
    rw [edge_at h len bd]
    let F := badAtTerminalContext (base s) h
    have g := F.parent_encode_low (s:=i) hy hi (r:=0) (Nat.lt_succ_self _) b
    change _ = (par s 0 i).map (fun p => if p < y then p else p+b*(x-y)) at g
    rw [e, Option.map_some, if_neg (Nat.not_lt.mpr yp)] at g
    exact g
  have pos := ((base (expand s n)).row.parent_values link).2
  rw [diff link]
  exact (Nat.add_sub_of_le (Nat.le_of_lt pos)).symm

theorem parent_ge (s : ZeroY.Expr) (hi : y < i) (lt : val s 0 y < val s 0 i) :
    ∃ p, par s 0 i = some p ∧ y ≤ p ∧ p < i := by
  have pos := (base s).positive y
  cases e : par s 0 i with
  | none =>
    have o : val s 0 i = 1 := (base s).rootsOne i e
    change 0 < val s 0 y at pos
    omega
  | some p =>
    refine ⟨p,rfl,?_,(base s).row.forest.parent_left e⟩
    exact ((restrictedParent_some_iff linearForest (val s 0) i p).mp e).2.2.2 y
      (ZeroY.linearParent_ancestor_of_lt hi) pos lt

theorem within_block (h : BadAt (base s) 0 1 x y) (len : s.values.length-1=x)
    (above : ∀ l, y<l → l≤x → val s 0 y < val s 0 l)
    (hb : b ≤ n) (hy : y ≤ i) (hi : i < x) :
    val (expand s n) 0 (i+b*(x-y)) + val s 0 y =
      val s 0 i + val (expand s n) 0 (y+b*(x-y)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases Nat.eq_or_lt_of_le hy with rfl|yi
    · exact Nat.add_comm _ _
    obtain ⟨p,hp,yp,pi⟩ := parent_ge s yi (above i yi (by omega))
    have le := Nat.mul_le_mul_right (x-y) hb
    have prev := ih p pi yp (by omega)
    have old := ((base s).row.parent_values hp).2
    change val s 0 p < val s 0 i at old
    rw [costep h len hb yi (by omega) (by omega) hp yp, val_at h len (by omega)
      (Nat.le_refl 1), orig_at hy hi]
    have e : val s 1 i = val s 0 i - val s 0 p := diff hp
    omega

theorem displacement (h : BadAt (base s) 0 1 x y) (len : s.values.length-1=x)
    (above : ∀ l, y<l → l≤x → val s 0 y < val s 0 l)
    (hb : b ≤ n) (hy : y ≤ i) (hi : i < x) :
    val (expand s n) 0 (i+b*(x-y)) =
      val s 0 i + b*(val s 0 x - 1 - val s 0 y) := by
  have lt : y < x := (line s 1).forest.parent_left h.1
  suffices key : val (expand s n) 0 (y+b*(x-y)) =
      val s 0 y + b*(val s 0 x - 1 - val s 0 y) by
    have eq := within_block h len above hb hy hi
    omega
  clear hy hi
  induction b with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using (before_at s n lt len 0).1
  | succ b ih =>
    have ib := ih (Nat.le_of_succ_le hb)
    obtain ⟨p,hp,yp,px⟩ := parent_ge s lt (above x lt (Nat.le_refl _))
    have hl := Nat.mul_le_mul_right (x-y) hb
    have prev := within_block h len above (Nat.le_of_succ_le hb) yp px
    have old : val s 0 p < val s 0 x := ((base s).row.parent_values hp).2
    have amt : val s 0 y < val s 0 x := above _ lt (Nat.le_refl _)
    have old1 : val s 1 x = val s 0 x - val s 0 p := diff hp
    have h1 : val s 1 x = val s 1 y + 1 := h.2
    have addr : y + (b+1)*(x-y) = x+b*(x-y) := by rw [Nat.succ_mul]; omega
    have value := root_value h len hb (Nat.le_refl 1)
    rw [addr] at value ⊢
    rw [costep h len (Nat.le_of_succ_le hb) lt (Nat.le_refl _) (by omega) hp yp,
      value, Nat.succ_mul]
    omega

#print axioms displacement
end OneY.YCertificate
