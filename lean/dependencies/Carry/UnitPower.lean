import Carry.UnitCrest
import OneY.PairPTO.Shallow

/-! The last pair of an actual seed expansion needs no preparatory
lowering. Its next expansion realizes the entire capped template. -/
namespace OneY.PairPTO.Native.Mixed
open Numeric RootGeometry Window.Relax
variable {r H x y i L s : ℕ}

theorem flat (l : x≤L) : (layers (word (power s L)) s).row.value x=1 := by
  let a := layers (word (power s L)) s
  have z : height a.row x=0 :=
    power_shallow s L le_rfl (by rw [power_length];omega)
  apply a.rootsOne
  cases e : a.row.forest.parent x with
  | none => rfl
  | some q =>
    have lt := (parent_exists_iff_lt_height a.row (a.positive x) 0).mp ⟨q,e⟩
    omega

theorem unit_bad (r H : ℕ) : BadAt (word (power (r+1) (H+1))) r H (H+1) H := by
  let a := layers (word (power (r+1) (H+1))) r
  have hi : height a.row (H+1)=H+1 :=
    power_height (Nat.lt_succ_self r) (le_refl (H+1))
  have p : (rows a.row H).forest.parent (H+1)=some H :=
    power_parent (Nat.lt_succ_self r) (Nat.lt_succ_self H) le_rfl
  have h : topValue a.row (H+1)=1 := flat (s:=r+1) (le_refl (H+1))
  rw [topValue,hi] at h
  change (rows a.row H).difference (H+1)=1 at h
  simp only [Row.difference,p] at h
  exact ⟨p,show (rows a.row H).value (H+1)=(rows a.row H).value H+1 by omega⟩

theorem unit_pay (r H : ℕ) : EndPay r H (power (r+1) (H+1)) :=
  ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ =>
    ⟨le_rfl,⟨fun _ _ => rfl,fun _ _ => rfl⟩,rfl,fun _ => rfl⟩,
    fun _ _ => rfl,unit_bad r H⟩

theorem unit_root (r H : ℕ) :
    let a := power (r+1) (H+1)
    findBadRoot a.values a.legal (H+1)=some ⟨r,H,H⟩ := by
  intro a
  cases z : findBadRoot a.values a.legal (H+1) with
  | none =>
    have q : (ofSequence a.values).forest.parent (H+1)=some H :=
      power_parent (Nat.zero_lt_succ r) (Nat.lt_succ_self H) (Nat.zero_le _)
    rw [(findBadRoot_none_iff _ _ _).mp z] at q
    contradiction
  | some b => exact congrArg some (rootAddress_unique (w:=⟨r,H,H⟩)
      (findBadRoot_sound _ _ _ z).2 (unit_bad r H))

def slice (r H L : ℕ) := expand (power (r+1) (H+1)) L

theorem size (r H L : ℕ) : (slice r H L).values.length=H+1+L := by
  let a := power (r+1) (H+1)
  have e : a.values.length-1=H+1 := by dsimp [a];rw [power_length];omega
  have e' : findBadRoot a.values a.legal (a.values.length-1)=some ⟨r,H,H⟩ :=
    by rw [e];exact unit_root _ _
  change (expandValues a.values a.legal L).length=_
  rw [expandValues_of_badRoot _ _ _ e',reconstructedValues_length,e]
  simp

theorem table (hi : i≤r) (xy : x≤y) (l : y<(slice r H L).values.length) :
    scores (word (slice r H L)) i x y = Cap.seed r H i x y :=
  (paid_score (power_length _ _) (unit_bad r H) (unit_root r H) L l).trans
    (template (unit_pay r H) hi xy)

#print axioms unit_root
#print axioms table
end OneY.PairPTO.Native.Mixed
