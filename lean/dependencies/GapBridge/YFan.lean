import GapBridge.YMove
import GapBridge.YStar

/-!
# Which endpoint survives a second expansion?

The same calculation applies to the two different stars. The first
step has length-three blocks. The second step moves a whole array of
such blocks. The surviving row 1 parent controls the next reduction.
-/
namespace OneY.Star
open Numeric YCertificate PairPTO

structure Fan (s : ZeroY.Expr) (u : ℕ) : Prop where
  len : s.values.length-1 = u+4
  unit : BadAt (base s) 0 0 (u+4) (u+1)
  cut : BadAt (base s) 0 1 (u+3) u
  up : ∀ i, u < i → i ≤ u+3 → val s 0 u < val s 0 i

theorem fan_a : Fan A 7 := by
  refine ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  intro i l h
  have cases : i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

theorem fan_c : Fan C 3 := by
  refine ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  intro i l h
  have cases : i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

def stride (m : ℕ) := 3 + m*3
def endpt (u m : ℕ) := u + stride m
def double (s : ZeroY.Expr) (m n : ℕ) := expand (expand s m) n

namespace Fan
variable {s : ZeroY.Expr} {u m n i r b : ℕ} (F : Fan s u)
include F

theorem length (m : ℕ) : (expand s m).values.length-1 = endpt u m := by
  rw [computed s m F.len F.unit,List.length_map,List.length_range]
  rw [show u+4-(u+1)=3 by omega]
  unfold endpt stride
  omega

theorem old (m r : ℕ) :
    val (expand s m) r u = val s r u ∧ par (expand s m) r u = par s r u :=
  before_at _ _ (by omega) F.len r

theorem last (m r : ℕ) : val (expand s m) r (endpt u m) = val s r (u+3) ∧
    par (expand s m) r (endpt u m) =
      (par s r (u+3)).map (fun p => if p < u+1 then p else p+m*3) := by
  have z : u+4-(u+1)=3 := by omega
  have e : endpt u m = u+3 + m*(u+4-(u+1)) := by unfold endpt stride;rw [z]; omega
  rw [e, val_at F.unit F.len (by omega) (Nat.zero_le _),
      orig_at (by omega : u+1≤u+3) (by omega), copy_parent F.unit F.len
        (Nat.le_refl m) (by omega) (by omega),z]
  exact ⟨rfl,rfl⟩

theorem bad (m : ℕ) : BadAt (base (expand s m)) 0 1 (endpt u m) u := by
  change par (expand s m) 1 (endpt u m) = some u ∧
    val (expand s m) 1 (endpt u m) = val (expand s m) 1 u + 1
  have p : par s 1 (u+3) = some u := F.cut.1
  rw [(F.last m 1).2,(F.last m 1).1,(F.old m 1).1,p,Option.map_some,if_pos (Nat.lt_succ_self _)]
  exact ⟨rfl,F.cut.2⟩

theorem greater (m : ℕ) : ∀ i, u < i → i ≤ endpt u m →
    val (expand s m) 0 u < val (expand s m) 0 i := by
  intro i hi he
  have bound : i < u+4+m*(u+4-(u+1)) := by
    rw [show u+4-(u+1) = 3 by omega]
    unfold endpt stride at he
    omega
  rw [(F.old m 0).1,val_at F.unit F.len bound (Nat.le_refl _),
    orig,if_neg (by omega : ¬ i < u+1), show u+4-(u+1)=3 by omega]
  have := Nat.mod_lt (i-(u+1)) (by decide : 0<3)
  exact F.up _ (by omega) (by omega)

theorem total (m n : ℕ) :
    (double s m n).values.length = u + (n+1)*stride m := by
  unfold double
  rw [computed _ _ (F.length m) (F.bad m),List.length_map,List.length_range,endpt,
    Nat.add_sub_cancel_left,Nat.succ_mul]
  omega

theorem keep_before (m n : ℕ) {i : ℕ} (hi : i < u) :
    (double s m n).values[i]? = s.values[i]? := by
  have p : i < (expand s m).values.length-1 := by rw [F.length];unfold endpt; omega
  exact (expandValues_prefix _ _ n p).trans (expandValues_prefix _ _ m (by rw [F.len];omega))

theorem blocks (m : ℕ) (hb : b ≤ n) (hu : u ≤ i) (hi : i < endpt u m) :
    val (double s m n) 0 (i+b*stride m) =
      val (expand s m) 0 i + b*(val s 0 (u+3)-1-val s 0 u) := by
  have k := displacement (F.bad m) (F.length m) (F.greater m) hb hu hi
  rw [(F.last m 0).1,(F.old m 0).1,show endpt u m-u = stride m by unfold endpt; omega] at k
  exact k

theorem returns (m : ℕ) (hb : b ≤ n) (hr : 1 ≤ r) :
    par (double s m n) r (u+b*stride m) = par s r u ∧
    val (double s m n) r (u+b*stride m) = val s r u := by
  have e : endpt u m - u = stride m := by unfold endpt; omega
  obtain ⟨v,p⟩ := F.old m r
  exact ⟨by simpa only [double,e] using (root_parent (F.bad m) (F.length m) hb hr).trans p,
    by simpa only [double,e] using (root_value (F.bad m) (F.length m) hb hr).trans v⟩

end Fan

theorem shift_a (m : ℕ) {n b i : ℕ} (hb : b ≤ n) (l : 7 ≤ i) (h : i < endpt 7 m) :
    val (double A m n) 0 (i+b*stride m) = val (expand A m) 0 i + b*12 :=
  fan_a.blocks m hb l h

theorem shift_c (m : ℕ) {n b i : ℕ} (hb : b ≤ n) (l : 3 ≤ i) (h : i < endpt 3 m) :
    val (double C m n) 0 (i+b*stride m) = val (expand C m) 0 i + b*7 :=
  fan_c.blocks m hb l h

theorem seam_a (m : ℕ) {n b : ℕ} (hb : b ≤ n) :
    par (double A m n) 1 (7+b*stride m) = some 3 ∧
    val (double A m n) 1 (7+b*stride m) = 2 := fan_a.returns m hb (Nat.le_refl 1)

theorem seam_c (m : ℕ) {n b : ℕ} (hb : b ≤ n) :
    par (double C m n) 1 (3+b*stride m) = none ∧
    val (double C m n) 1 (3+b*stride m) = 1 := fan_c.returns m hb (Nat.le_refl 1)

theorem seam_bad (m : ℕ) {n b : ℕ} (hb : b ≤ n) :
    BadAt (base (double A m n)) 0 1 (7+b*stride m) 3 := by
  have p : 3 < endpt 7 m := by unfold endpt; omega
  have head : val (double A m n) 1 3 = val A 1 3 :=
    (before_at _ _ p (fan_a.length m) 1).1.trans
      (before_at A m (by decide) fan_a.len 1).1
  refine ⟨(seam_a m hb).1,?_⟩
  change val _ 1 _ = val _ 1 _ + 1
  rw [head,(seam_a m hb).2]
  rfl

theorem seam_bad_c (m : ℕ) {n b : ℕ} (hb : b ≤ n) :
    ∃ p, BadAt (base (double C m n)) 0 0 (3+b*stride m) p := by
  let z := 3+b*stride m
  let t := double C m n
  have v : val t 1 z = 1 := (seam_c m hb).2
  change (base t).row.difference z = 1 at v
  unfold Row.difference at v
  cases e : (base t).row.forest.parent z with
  | none => rw [e] at v; contradiction
  | some p =>
    rw [e] at v
    have l := ((base t).row.parent_values e).2
    refine ⟨p,e,?_⟩
    change (base t).row.value z = (base t).row.value p + 1
    change (base t).row.value z - (base t).row.value p = 1 at v
    omega

#print axioms shift_a
#print axioms seam_bad
#print axioms seam_bad_c
end OneY.Star
