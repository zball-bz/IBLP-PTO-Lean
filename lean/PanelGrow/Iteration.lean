import PanelGrow.Neighbor

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! An arithmetically definable transition can be iterated any
internally finite number of times. The witness is an actual number
code in the model. Only standard arithmetic is used in its construction. -/
open Encodable

abbrev Transition := ∀ A : World, A.N → A.N → A.N
def records (F : Transition) (A : World) (s x n t : A.N) :=
  ∃ l, nth A l 0=s ∧ nth A l n=t ∧
    ∀ i, i<n → nth A l (i+1)=F A x (nth A l i)

namespace Iteration
variable {F : Transition} (d : DefBinary F)
include d

theorem represented {Γ : Context} {s x n t : Value Γ}
    (a : Term Γ s) (b : Term Γ x) (c : Term Γ n) (e : Term Γ t) :
    Def Γ (fun A w => records F A (s A w) (x A w) (n A w) (t A w)) := by
  unfold records
  repeat' first | arith_step | apply d

omit d in
theorem actual (s x n t : ℕ) :
    records F genuine s x n t ↔ (F genuine x)^[n] s=t := by
  constructor
  · rintro ⟨l,p,u,g⟩
    have r : ∀ i : ℕ, i≤n → (F genuine x)^[i] s=nth genuine l i := by
      intro i
      induction i with
      | zero => exact fun _ => p.symm
      | succ i ih =>
        intro b
        have h := g i ((lt_std ..).mpr b)
        rw [add_std] at h
        rw [Function.iterate_succ_apply',ih (Nat.le_of_succ_le b)]
        exact h.symm
    exact (r n le_rfl).trans u
  intro g
  let f := fun i : ℕ => (F genuine x)^[i] s
  let l := (List.range (n+1)).map f
  have r (i : ℕ) (h : i≤n) : nth genuine (encode l) i=f i := by
    rw [nth_std,read_nums]
    simp only [l,List.getElem?_map,List.getElem?_range (Nat.lt_succ_of_le h)]
    rfl
  refine ⟨encode l,r 0 (Nat.zero_le _),(r n le_rfl).trans g,?_⟩
  intro i h
  rw [lt_std] at h
  erw [add_std,r (i+1) h,r i h.le]
  exact Function.iterate_succ_apply' _ _ _

theorem uniform (A : World) : ∀ s x n, ∃ t, records F A s x n t ∧
    ∀ u, records F A s x n u → u=t := by
  apply Arith.transfer (P:=fun A => ∀ s x n, ∃ t, records F A s x n t ∧
    ∀ u, records F A s x n u → u=t)
  · repeat' first | arith_step | apply represented d
  intro s x n
  exact ⟨_,(actual ..).mpr rfl,fun u h => ((actual ..).mp h).symm⟩

def iterate (d : DefBinary F) (A : World) (s x n : A.N) := (uniform d A s x n).choose

theorem correct (A : World) (s x n t : A.N) :
    iterate d A s x n=t ↔ records F A s x n t :=
  ⟨fun z => z ▸ (uniform d A s x n).choose_spec.1,
    fun u => ((uniform d A s x n).choose_spec.2 t u).symm⟩

theorem term {Γ : Context} {s x n : Value Γ} (a : Term Γ s) (b : Term Γ x) (c : Term Γ n) :
    Term Γ (fun A w => iterate d A (s A w) (x A w) (n A w)) := by
  intro Δ π h y m
  exact (represented d (a.comp h) (b.comp h) (c.comp h) m.term).congr
    fun _ _ => (correct d _ _ _ _ _).symm

theorem evaluated (s x n : ℕ) : iterate d genuine s x n=(F genuine x)^[n] s :=
  (correct d ..).mpr ((actual ..).mpr rfl)

theorem first (A : World) : ∀ s x, iterate d A s x 0=s := by
  apply Arith.transfer (P:=fun A => ∀ s x, iterate d A s x 0=s)
  · repeat' first | arith_step | apply term d
  intro s x;exact evaluated d s x 0

theorem next (A : World) : ∀ s x n, iterate d A s x (n+1)=F A x (iterate d A s x n) := by
  apply Arith.transfer (P:=fun A => ∀ s x n, iterate d A s x (n+1)=F A x (iterate d A s x n))
  · repeat' first | arith_step | apply term d | apply d
  intro s x n
  rw [add_std,evaluated,evaluated];exact Function.iterate_succ_apply' _ _ _

#print axioms next
#print axioms term
end Iteration

end
end GapStudy.ThreeSort.Local.Arith.Moves
