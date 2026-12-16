import GapNext.DynamicMany

/-! Additive room at a strict-root edge. The ordinal induction is adapted from
OneYTruth/PairPTO/Epsilon of WO-PTO-Lean b4dc246 (Apache-2.0). -/
namespace GapStudy.GapNext.Dynamic
open OneY.PairPTO OneY.PairPTO.Window.Relax
open OneY.PairPTO.Source (Request schedule fair Stage)
open Ordinal
variable {r m n i j k c u p q a t l : ℕ}


open scoped Ordinal
variable {p x y h v : Point (r+1)}

theorem insert_below (a : Edge p x y) (b : v < p) (c : h < x) :
    ∃ j, h < j ∧ j < x ∧ Edge v j x := by
  classical
  have d : v < x := (rel_shape a).2.1.elim (fun e => b.trans_eq e) (fun l => b.trans l)
  let A : Finset (Point (r+1)) := {v,h,x}
  have k : x < y := (rel_shape a).2.2
  have e (i) (t : i ∈ A) : i < y := by
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at t
    rcases t with rfl|rfl|rfl
    · exact d.trans k
    · exact c.trans k
    exact k
  have u : v∈A := by simp [A]
  have t : h∈A := by simp [A]
  have l : x∈A := by simp [A]
  obtain ⟨g⟩ := partial_exists l e a
  have g₁ := g.inc t l c
  have g₂ := g.endAt u l b (weaken b a)
  rw [g.fixed t c] at g₁
  rw [g.fixed u d] at g₂
  exact ⟨_,g₁,g.below l,g₂⟩

theorem depth_lt {x y : Point (r+1)} (l : x < y) : depth x < depth y :=
  (typein_lt_typein (α:=Point (r+1)) (· < ·)).mpr l

theorem room (a : Edge p x y) (b : h < x) : depth h+ω^depth p≤depth x := by
  induction p using (show WellFounded ((· < ·) : Point (r+1) → _ → Prop) from
      wellFounded_lt).induction generalizing h x y with
  | h p ih =>
    by_cases e : depth p=0
    · rw [e,opow_zero,←Order.succ_eq_add_one]
      exact Order.succ_le_iff.mpr (depth_lt b)
    apply (Ordinal.add_le_iff (opow_ne_zero _ omega0_ne_zero)).mpr
    intro d hd
    obtain ⟨z,hz,n,hd'⟩ := (lt_omega0_opow e).mp hd
    obtain ⟨s,rfl⟩ := typein_surj (α:=Point (r+1)) (· < ·) (hz.trans (typein_lt_type _ _))
    have sp : s < p := (typein_lt_typein (α:=Point (r+1)) (· < ·)).mp hz
    have many (m : ℕ) : ∃ v, v < x ∧ depth h + ω^depth s * (m:Ordinal) ≤ depth v := by
      induction m with
      | zero => exact ⟨h,b,by simp⟩
      | succ m prev =>
        obtain ⟨w,wx,low⟩ := prev
        obtain ⟨v,wv,vx,j⟩ := insert_below a sp wx
        refine ⟨v,vx,?_⟩
        rw [Nat.cast_add_one,mul_add_one,←add_assoc]
        exact le_trans (add_le_add_left low _) (ih s sp j wv)
    obtain ⟨v,vx,q⟩ := many n
    exact (add_lt_add_right hd' _).trans (q.trans_lt (depth_lt vx))

theorem power (a : Edge p x y) (b : p < x) : ω^depth p≤depth x :=
  le_add_self.trans (room a b)

#print axioms room
end GapStudy.GapNext.Dynamic

