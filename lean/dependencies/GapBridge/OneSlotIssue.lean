import GapBridge.OneSlot

/-!
Track the single top slot through the original finite constructions.
Adapted from OneY/PairPTO/{Issue,Packages}.lean in Phyrion1343/WO-PTO-Lean
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Only the bottom row can be used on the highest band.
-/
namespace OneY.PairPTO.Scores
open Price (old old_of_lt old_of_ge old_cut)
open Score (Full copy_internal)
variable {D E : Scores} {s n m p q t x y a : Nat} {e : Nat → Nat}
theorem Private.supply_low (priv : Private D s n q t x y)
    (h : Valid D s n) (hs : 1 < s) (hp : p < q) (px : Full (D 0) n p x) :
    ∃ m E e z, SingleTop s n D m E e ∧ Supplied D E s n m p t x y z e := by
  have htx := priv.left
  have hxy := priv.right
  have hyn := priv.bound
  have hqt := priv.lower
  have hpx : p < x := by omega
  have h0 : 0 < s := by omega
  have v := h.layer h0
  have qn : q < n := by omega
  let j := Score.row (D 0) q
  let z := y + (y - x)
  let A := copy D x y 0 j
  let b := old x y
  let n₁ := n + (y - x)
  have pay : j + 1 ≤ D 0 x y := by
    dsimp [j]
    rw [v.row qn]
    exact priv.read
  have first : Prepare s n D n₁ A b := Prepare.one hxy hyn h0 pay
  have hyz : y < z := by unfold z; omega
  have hzn : z < n₁ := by unfold z n₁; omega
  have cut₁ : b x = y := old_cut hxy
  have end₁ : b y = z := old_of_ge (Nat.le_of_lt hxy)
  have pay' := Nat.le_trans pay (first.ge (Nat.le_of_lt hxy))
  rw [cut₁, end₁] at pay'
  let B := copy A y z 0 j
  let d := old y z
  let n₂ := n₁ + (z - y)
  have second : Prepare s n₁ A n₂ B d := Prepare.one hyz hzn h0 pay'
  have t₁ : b t = t := old_of_lt htx
  have top₁ := Nat.lt_of_lt_of_le priv.topLeft (first.ge (Nat.le_of_lt htx))
  rw [t₁, cut₁] at top₁
  have early : ∀ {i a w}, w < z → B i a w = A i a w :=
    fun hw => copy_internal hw
  have start : ∀ {i a w}, w < y → A i a w = D i a w :=
    fun hw => copy_internal hw
  have w : SingleTop s n D n₁ A b := SingleTop.one hxy hyn h0 pay (.inl hs)
  have k : SingleTop s n₁ A n₂ B d := SingleTop.one hyz hzn h0 pay' (.inl hs)
  refine ⟨n₂, B, d ∘ b, z, w.trans k, first.trans second, ?_, ?_, hyz, ?_, ?_, ?_, ?_⟩
  · intro a ax
    rw [Function.comp_apply, show b a = a from old_of_lt ax]
    exact old_of_lt (Nat.lt_trans ax hxy)
  · rw [Function.comp_apply, cut₁]
    exact old_cut hyz
  · rw [early (Nat.lt_trans hxy hyz), start hxy]
    exact priv.topLeft
  · rw [early hyz]
    exact top₁
  · have pj : Score.row (D 0) p < j := v.strict_rows px priv.supply hp
    have prior : D 0 p p ≤ j := by
      rw [← v.row (by omega : p < n)]
      exact pj
    have ret : A 0 x y = min (min j (D 0 x y)) (D 0 x x) := by
      have ret := Score.copy_pay (D := D 0) (j := j) (k := 0)
        hxy (Nat.le_refl _) hxy (Nat.le_refl _)
      rw [old_cut hxy] at ret
      exact ret
    rw [early (by omega : p < z), start (by omega : p < y), early hyz, ret]
    have := v.bound hxy hyn
    omega
  · intro a ax f
    have ay := Nat.lt_trans ax hxy
    have hA : Full (A 0) n₁ a x := by
      refine ⟨f.le, by unfold n₁; omega, ?_⟩
      rw [start hxy, start ay]
      exact f.score
    have hA' := first.full f
    rw [cut₁, show b a = a from old_of_lt ax] at hA'
    have hB : ∀ {w}, w < z → Full (A 0) n₁ a w → Full (B 0) n₂ a w := by
      intro w wz g
      have wn := g.valid
      refine ⟨g.le, by unfold n₂; omega, ?_⟩
      rw [early wz, early (Nat.lt_trans ay hyz)]
      exact g.score
    exact ⟨hB (Nat.lt_trans hxy hyz) hA, hB hyz hA'⟩
theorem Private.issue_low (priv : Private D s n q t x y)
    (h : Valid D s n) (hs : 1 < s) (hp : p < q) (px : Full (D 0) n p x) :
    ∃ m E e, SingleTop s n D m E e ∧ Issued D E s n m p t x y e := by
  obtain ⟨l, A, b, z, p0, supplied⟩ := priv.supply_low h hs hp px
  have xy := priv.right
  have tx := priv.left
  have yz := supplied.after
  have txz : t < z := by omega
  have zl : z < l := by
    rw [← supplied.cut]
    exact supplied.prep.slot (Nat.lt_trans priv.right priv.bound)
  have v := supplied.prep.valid h
  have hk : s - 1 < s := by omega
  have pay : 0 + 1 ≤ A (s - 1) t z := by
    have hleft := Nat.lt_of_lt_of_le priv.topLeft (supplied.prep.ge (Nat.le_of_lt tx))
    rw [supplied.fixed tx, supplied.cut] at hleft
    exact hleft
  let B := copy A t z (s - 1) 0
  let m := l + (z - t)
  let e := old t z ∘ b
  have last : Prepare s l A m B (old t z) := Prepare.one txz zl hk pay
  have total : Prepare s n D m B e := supplied.prep.trans last
  have fixed : ∀ {a}, a < t → e a = a := by
    intro a ha
    unfold e
    rw [Function.comp_apply, supplied.fixed (Nat.lt_trans ha tx), old_of_lt ha]
  have cut : e t = z := by
    unfold e
    rw [Function.comp_apply, supplied.fixed tx, old_cut txz]
  have equal : ∀ {i a w}, w < z → B i a w = A i a w :=
    fun hw => copy_internal hw
  have early : ∀ {i a w}, w < z → Full (A i) l a w → Full (B i) m a w := by
    intro i a w wz f
    refine ⟨f.le, by unfold m; omega, ?_⟩
    rw [equal wz, equal (Nat.lt_of_le_of_lt f.le wz)]
    exact f.score
  have pt := Nat.lt_of_lt_of_le hp priv.lower
  have ptx := Nat.lt_trans pt tx
  have xz := Nat.lt_trans xy yz
  have p1 : SingleTop s l A m B (old t z) := SingleTop.one txz zl hk pay (.inr rfl)
  refine ⟨m, B, e, p0.trans p1, total, fixed, ⟨total.strict, ?_, by rw [cut]; exact txz⟩,
    ?_, by rw [cut]; exact yz, ?_, ?_⟩
  · intro a ha
    rw [fixed ha]
    exact ha
  · rw [fixed pt]
    refine ⟨Nat.le_of_lt pt, tx, xy, by unfold m; omega, ?_, ?_,
      early xz (supplied.incoming ptx px).1, ?_⟩
    · rw [equal xz]
      exact supplied.topLeft
    · rw [equal yz]
      exact supplied.topRight
    · rw [equal (Nat.lt_trans pt txz), equal yz]
      exact supplied.read
  · intro i hi
    have lower := v.lower hi hk txz zl pay
    have full := (v.layer (Nat.lt_trans hi hk)).copy_full_below (j := 0)
      txz zl (Nat.le_refl _) txz hi lower lower (.refl (Nat.lt_trans txz zl))
    unfold e
    rw [Function.comp_apply, supplied.fixed tx]
    exact full
  · intro a ha at' ax
    have ax' := Nat.lt_trans ha tx
    have fa := supplied.prep.full at'
    rw [supplied.fixed ax', supplied.fixed tx] at fa
    have incoming := supplied.incoming ax' ax
    rw [fixed ha]
    exact ⟨early txz fa, early xz incoming.1, early yz incoming.2⟩


namespace Packed
variable {D E : Scores} {s z w n p t x y q c u k j v : Nat} {C e : Nat → Nat}
theorem issue_low (b : Packed D s z n C p t) (h : Valid D s z) (hs : 1 < s)
    (inc : ∀ {a b}, a < b → b < n → C a < C b) (hpq : q < p) (hpn : p < n) :
    ∃ w E e x y, SingleTop s z D w E e ∧ Issued D E s z w (C q) t x y e ∧ Packed E s w n (e ∘ C) q t := by
  obtain ⟨x, y, priv, _⟩ := b.pair
  have tx := h.lower_le (by omega : 0 < s - 1) (by omega) (Nat.le_of_lt priv.left)
    (Nat.lt_trans priv.right priv.bound) priv.topLeft
  have v := h.layer (by omega : 0 < s)
  have early := inc hpq hpn
  have qt := Nat.lt_of_lt_of_le early priv.lower
  have qx := (b.rail (Nat.lt_trans hpq hpn) (Nat.le_of_lt qt)).trans tx v
  obtain ⟨w, E, e, p0, issued⟩ := priv.issue_low h hs early qx
  refine ⟨w, E, e, x, y, p0, issued, ⟨x, y, issued.package, ?_⟩, ?_⟩
  · intro a ha hlt
    have le : t ≤ C a := Nat.le_of_not_gt (fun l => Nat.not_lt_of_ge
      (Nat.le_of_lt (issued.gap.left l)) hlt)
    exact Nat.lt_of_lt_of_le issued.disjoint (issued.prep.mono le)
  · intro a ha hle
    have lt : C a < t := Nat.lt_of_not_ge (fun l => Nat.not_le_of_lt
      (Nat.lt_of_lt_of_le issued.gap.right (issued.prep.mono l)) hle)
    have at' := b.rail ha (Nat.le_of_lt lt)
    exact (issued.incoming lt at' (at'.trans tx v)).1

end Packed
end OneY.PairPTO.Scores
