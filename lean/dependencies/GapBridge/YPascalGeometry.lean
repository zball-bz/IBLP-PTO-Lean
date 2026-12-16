import GapBridge.YPascal

/-! The bottom triangle is invariant under a payment at a higher layer.
The entire upper update is the old update with the index shifted. -/
namespace OneY.Pascal
open Numeric YCertificate RootGeometry

structure Ramp (M : RowMountain) (x : Nat) : Prop where
  height : ∀ c, c ≤ x → M.height c = c
  edge : ∀ r c, r < c → c ≤ x → (M.row r).parent c = some (c-1)

namespace Ramp
variable {s : ZeroY.Expr} {x r i c : Nat} {C : LowerCopy.Context}

theorem start (s : ZeroY.Expr) (l : x < s.values.length) :
    Ramp (mountain (base (up s)).row (base (up s)).positive) x :=
  ⟨fun _ h => exact_height (Nat.lt_of_le_of_lt h l),
    fun r _ h g => (rows_up s r).2 _ (Nat.lt_of_le_of_lt g l) h⟩

theorem floor (h : Ramp C.mountain C.coordinates.x) : C.floor = C.coordinates.y :=
  h.height _ (Nat.le_of_lt C.coordinates.root_lt_last)

theorem rise (h : Ramp C.mountain C.coordinates.x) : C.rise = C.coordinates.length := by
  rw [LowerCopy.Context.rise, h.height _ (Nat.le_refl _), h.floor]
  rfl

theorem cone (h : Ramp C.mountain C.coordinates.x) (lo : C.coordinates.y < i)
    (hi : i ≤ C.coordinates.x) : C.InCone i := by
  have l : C.floor ≤ C.mountain.height i := by rw [h.height i hi,h.floor];omega
  have a := C.mountain.root_height l
  rw [h.height _ (Nat.le_trans (C.mountain.rootAt_le _ _) hi),h.floor] at a
  exact ⟨l,by rw [h.floor];exact a⟩

theorem lift_height (h : Ramp C.mountain C.coordinates.x) (c : Nat) : C.height c = c := by
  by_cases le : c ≤ C.coordinates.x
  · exact (C.height_original le).trans (h.height c le)
  have pos := C.coordinates.root_lt_last
  have lt : C.coordinates.y < c := by omega
  obtain ⟨lo,hi⟩ := C.coordinates.source_bounds c
  rw [← C.coordinates.encode_coordinates lt, C.height_encode lo hi, if_pos (h.cone lo hi),
    h.height _ hi,h.rise]
  rfl

theorem lift_edge (h : Ramp C.mountain C.coordinates.x) (rc : r < c) :
    C.parent r c = some (c-1) := by
  by_cases le : c ≤ C.coordinates.x
  · exact (C.parent_original le).trans (h.edge r c rc le)
  have p := C.coordinates.root_lt_last
  have yc : C.coordinates.y < c := by omega
  obtain ⟨lo,hi⟩ := C.coordinates.source_bounds c
  have e := C.coordinates.encode_coordinates yc
  unfold CopyCoordinates.Context.encode at e
  rw [← C.coordinates.encode_coordinates yc,C.parent_encode lo hi, h.floor,h.rise]
  simp only [h.cone lo hi,true_and]
  unfold CopyCoordinates.Context.encode
  split
  · split
    · rw [h.edge _ _ lo hi,Option.map_some]
      congr 1
      omega
    · rw [h.edge _ _ (by omega) hi,Option.map_some]
      congr 1
      omega
  · rw [h.edge _ _ (by omega) hi,Option.map_some,
      C.coordinates.parentCopy_bad _ (by omega : C.coordinates.y ≤ C.coordinates.source c - 1)]
    congr 1
    omega

theorem filled (h : Ramp C.mountain C.coordinates.x) (v : Nat → Nat)
    (r c : Nat) (rc : r ≤ c) :
    Reconstruction.value C.toRowMountain v r c = face v r c := by
  have main : ∀ n r, Reconstruction.value C.toRowMountain v r (r+n) = face v r (r+n) := by
    intro n
    induction n with
    | zero =>
      intro r
      have e := Reconstruction.value_top C.toRowMountain v r
      have ht : C.toRowMountain.height r = r := h.lift_height _
      rw [ht] at e
      exact e.trans (top v r).symm
    | succ n ih =>
      intro r
      have p : (C.toRowMountain.row r).parent (r+n+1) = some (r+n) :=
        h.lift_edge (by omega : r < r+n+1)
      rw [← Nat.add_assoc,Reconstruction.value_recurrence _ v p, ih r,adjacent v (by omega : r ≤ r+n),
        show r+n+1 = r+1+n by omega,ih (r+1),Nat.add_comm]
  simpa only [Nat.add_sub_of_le rc] using main (c-r) r
end Ramp

theorem term_eq {F G : TerminalCopy.Context} (m : F.mountain = G.mountain)
    (a : F.coordinates = G.coordinates) (l : F.level = G.level) : F = G := by
  cases F
  cases G
  simp only at m a l
  cases m
  cases a
  cases l
  rfl

theorem below_eq {F G : LowerCopy.Context} (m : F.mountain = G.mountain)
    (a : F.coordinates = G.coordinates) : F = G := by
  cases F
  cases G
  simp only at m a
  cases m
  cases a
  rfl

variable {s : ZeroY.Expr} {k j x y i : Nat}

theorem layers_up (s : ZeroY.Expr) (k : Nat) :
    layers (base (up s)) (k+1) = layers (base s) k := by
  rw [← layers_extract,extract_up]

theorem mountain_up (s : ZeroY.Expr) (k : Nat) :
    mountain (layers (base (up s)) (k+1)).row (layers (base (up s)) (k+1)).positive =
    mountain (layers (base s) k).row (layers (base s) k).positive :=
  mountain_eq_of_row_eq (layers (base (up s)) (k+1)).positive (layers (base s) k).positive
      (congrArg RootedRow.row (layers_up s k))

theorem paid (h : BadAt (base s) k j x y) :
    BadAt (base (up s)) (k+1) j x y := by
  rw [BadAt,layers_up]
  exact h

theorem upper_part (h : BadAt (base s) k j x y) (hi : i ≤ k) :
    lowerTowerValues (base (up s)) (paid h) (i+1) =
      lowerTowerValues (base s) h i := by
  suffices p : ∀ d i, i+d=k →
      lowerTowerValues (base (up s)) (paid h) (i+1) = lowerTowerValues (base s) h i from
    p (k-i) i (Nat.add_sub_of_le hi)
  intro d
  induction d with
  | zero =>
    intro i he
    have : i=k := by omega
    subst i
    have ctx : badAtTerminalContext (base (up s)) (paid h) = badAtTerminalContext (base s) h :=
      term_eq (mountain_up s k) rfl rfl
    rw [YCertificate.active,YCertificate.active,ctx,layers_up]
  | succ d ih =>
    intro i he
    have l : i < k := by omega
    have ctx : badAtLowerContext (base (up s)) (paid h) (Nat.succ_lt_succ l) =
        badAtLowerContext (base s) h l :=
      below_eq (mountain_up s i) rfl
    rw [lowerTowerValues_succ _ _ (Nat.succ_lt_succ l),lowerTowerValues_succ _ _ l,
      ctx,ih (i+1) (by omega)]

theorem shifted_value (h : BadAt (base s) k j x y) (l : x < s.values.length) (i : Nat) :
    lowerTowerValues (base (up s)) (paid h) 0 i =
      face (lowerTowerValues (base s) h 0) 0 i := by
  let C := badAtLowerContext (base (up s)) (paid h) (Nat.zero_lt_succ k)
  have r : Ramp C.mountain C.coordinates.x := Ramp.start s l
  rw [lowerTowerValues_succ _ _ (Nat.zero_lt_succ k),upper_part h (Nat.zero_le k)]
  exact r.filled _ 0 i (Nat.zero_le i)

#print axioms shifted_value
end OneY.Pascal
