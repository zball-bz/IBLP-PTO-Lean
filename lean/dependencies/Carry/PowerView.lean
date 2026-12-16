import Carry.FreeBound

/-! Literal base-d powers read off the least adequate guarded width
for every ordinal between consecutive integer points. -/
namespace OneY.PairPTO.Window.Relax.PowerView
open Numeric Ordinal
variable {n r j H h : ℕ} {α : Ordinal.{0}} {s t : GeneratedExpr}

def line (r H : ℕ) := (List.range (H+2)).map (fun i => (r+3)^i)
theorem full (r H : ℕ) : (powerWord (r+2) (H+1)).val.values=line r H :=
  Native.Mixed.values _ _

theorem more (r H : ℕ) : line r (H+1) = line r H ++ [(r+3)^(H+2)] := by
  unfold line
  rw [List.range_succ,List.map_append,List.map_singleton]

theorem increasing (r : ℕ) : StrictMono (fixed r) := by
  intro i j l;rw [finite,finite];exact roundRank_strict _ l

theorem locate (lo : seedRank (r+2)≤α) (hi : α<seedRank (r+3)) :
    ∃! H : ℕ, fixed (r+1) (H+2)≤α ∧ α<fixed (r+1) (H+3) := by
  have e : ∃ H, α<fixed (r+1) (H+3) := by
    rw [←guarded (r+1)] at hi
    obtain ⟨n,t⟩ := Ordinal.lt_iSup_iff.mp hi
    exact ⟨n,t.trans (increasing _ (by omega))⟩
  let z := Nat.find e
  have lower : fixed (r+1) (z+2)≤α := by
    by_cases q : z=0
    · rw [q,Cap.two_cols (Nat.succ_pos r)];exact lo
    have u := Nat.find_min e (show z-1<z by omega)
    rw [show z-1+3=z+2 by omega] at u
    exact le_of_not_gt u
  have upper : α<fixed (r+1) (z+3) := Nat.find_spec e
  refine ⟨z,⟨lower,upper⟩,?_⟩
  rintro j ⟨a,b⟩
  have l := (increasing _).lt_iff_lt.mp (a.trans_lt upper)
  have v := (increasing _).lt_iff_lt.mp (lower.trans_lt b)
  omega

theorem through (v l : List ℕ) (b : ℕ) (u : ¬ZeroY.SeqLt v l)
    (h : ZeroY.SeqLt v (l++[b])) :
    v=l ∨ ∃ x t, x<b ∧ v=l++x::t := by
  induction l generalizing v with
  | nil =>
    cases v with
    | nil => exact .inl rfl
    | cons x t =>
      cases h with
      | head q => exact .inr ⟨x,t,q,rfl⟩
      | tail _ a => cases a
  | cons a l ih =>
    cases v with
    | nil => exact False.elim (u (.nil ..))
    | cons x t =>
      cases h with
      | head e => exact False.elim (u (.head e))
      | tail _ e =>
        rcases ih t (fun q => u (.tail _ q)) e with rfl|⟨y,w,o,rfl⟩
        · exact .inl rfl
        exact .inr ⟨y,w,o,rfl⟩

theorem display (l : fixed (r+1) (H+2) ≤ rho t) (h : rho t < fixed (r+1) (H+3)) :
    t.val.values=line r H ∨
      ∃ x w, x<(r+3)^(H+2) ∧ t.val.values=line r H++x::w := by
  rw [Cap.fixed_power (Nat.succ_pos r) H] at l
  rw [Cap.fixed_power (Nat.succ_pos r) (H+1)] at h
  have b := (typein_lt_typein GeneratedLt).mp h
  change ZeroY.SeqLt t.val.values (powerWord (r+2) (H+1+1)).val.values at b
  rw [full,more] at b
  apply through _ _ _ _ b
  intro a
  rw [←full] at a
  exact l.not_gt ((typein_lt_typein GeneratedLt).mpr a)

theorem first_two (l : seedRank (r+2)<rho t) (h : rho t<seedRank (r+3)) :
    ∃ x w, t.val.values=1::(r+3)::x::w := by
  have a := (typein_lt_typein GeneratedLt).mp l
  have b := (typein_lt_typein GeneratedLt).mp h
  change ZeroY.SeqLt [1,r+3] t.val.values at a
  change ZeroY.SeqLt t.val.values [1,r+4] at b
  generalize e : t.val.values=v at *
  cases a with
  | head l => cases b <;> omega
  | tail _ u =>
    cases b with
    | head q => omega
    | tail _ v =>
      cases u with
      | head q => cases v with
        | head hv => omega
        | tail _ impossible => cases impossible
      | tail _ w =>
        cases w with
        | nil x l => exact ⟨_,_,rfl⟩

theorem barrier (r n : ℕ) (low : seedRank (r+2)≤cost (r+1) n) :
    ∃! H : ℕ, fixed (r+1) (H+2)≤cost (r+1) n ∧ cost (r+1) n<fixed (r+1) (H+3) :=
  locate low (strict_free ..)

#print axioms locate
#print axioms display
#print axioms first_two
end OneY.PairPTO.Window.Relax.PowerView
