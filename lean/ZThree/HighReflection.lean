import ZThree.ReflectFormula

/-!
A single high position agreeing with a finite list of formulas
at the full requested level, on *all* assignments from the position.
One may require it to contain all elements of any given set and
impose extra supported closure requirements at the same time.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OneY.PairPTO.ACA.Second Formula
open OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Reduct (width)
variable {M : Model} {D : Basis M} {W : Scope D}
    {K S : Space D} {a : Obj D}
    {p : Formula} {b : Bool} {j r : ℕ}

def Accurate (W : Scope D) (p : Formula) (t : Obj D) :=
  Trans t → ∀ σ, (∀ i, mem (σ i) t) → (Holds W σ p ↔ HoldsSet t σ p)

theorem reads_level [Adequate D] (l : Limit S) (σ : ℕ → Obj D) (p : Formula) :
    HoldsSet (level S) σ p ↔ Holds (.atLimit S l) σ p := by
  induction p generalizing σ with
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | ex _ _ ih => exact exists_congr fun x => and_congr (mem_level _ _) (ih _)
  | _ => rfl

theorem same_values (p : Formula) (W : Scope D) (t : Obj D) (σ ρ : ℕ → Obj D)
    (d : ∀ i, p.free false i → σ i=ρ i) :
    (Holds W σ p ↔ Holds W ρ p) ∧ (HoldsSet t σ p ↔ HoldsSet t ρ p) := by
  induction p generalizing σ ρ with
  | eq i j | rel _ i j =>
    simp only [Holds,HoldsSet,d i ⟨rfl,.inl rfl⟩,d j ⟨rfl,.inr rfl⟩,iff_self,and_self]
  | mem | exSet => exact ⟨Iff.rfl,Iff.rfl⟩
  | neg _ ih => exact ⟨not_congr (ih _ _ d).1,not_congr (ih _ _ d).2⟩
  | and _ _ ih jh =>
    have a := ih σ ρ (fun i e => d _ (.inl e))
    have b := jh σ ρ (fun i e => d _ (.inr e))
    exact ⟨and_congr a.1 b.1,and_congr a.2 b.2⟩
  | ex k p ih =>
    have e (x : Obj D) (i) (l : p.free false i) :
        update σ k x i=update ρ k x i := by
      by_cases g : i=k
      · simp [g]
      rw [update_of_ne g,update_of_ne g,d _ ⟨fun _ => g,l⟩]
    exact ⟨exists_congr fun x => and_congr Iff.rfl (ih _ _ (e x)).1,
      exists_congr fun x => and_congr Iff.rfl (ih _ _ (e x)).2⟩

variable [OrderedBasis D]

theorem packed_assignments (D : Basis M) [OrderedBasis D] (n : ℕ) :
    ∃ (X : Type) (τ : Input D X) (σ : X → ℕ → Obj D), Packs τ ∧ Vars τ σ ∧
      ∀ t (ρ : ℕ → Obj D), (∀ i, mem (ρ i) t) →
        ∃ x, WithinSet t τ x ∧ ∀ i, i<n → σ x i=ρ i := by
  induction n with
  | zero => exact ⟨Obj D,OneArg D,fun x _ => x,.one _,fun _ => rfl,
      fun _ _ h => ⟨_,.one (h 0),fun _ m => by omega⟩⟩
  | succ n ih =>
    obtain ⟨X,τ,σ,t,h,v⟩ := ih
    refine ⟨_,_,_,t.up,h.bind n,?_⟩
    intro a ρ k
    obtain ⟨x,m,q⟩ := v a ρ k
    refine ⟨(x,ρ n),m.bind (k _),?_⟩
    intro i l
    by_cases e : i=n
    · simp [e]
    simp only [update_of_ne e]
    exact q _ (by omega)

theorem FormulaAt.accurate (s : Prepared W (r+1) K)
    (p' : FormulaAt b j p) (d : j ≤ r+1) :
    Require W K (r+1) (Accurate W p) := by
  obtain ⟨X,τ,σ,k,v,u⟩ := packed_assignments D (width p)
  refine (p'.reflects s k v d).weaken ?_
  intro t _ h tr ρ m
  obtain ⟨x,a,e⟩ := u t ρ m
  have q := same_values p W t _ _ (fun i h => e i (BoundedDef.free_lt h))
  exact q.1.symm.trans ((h tr x a).trans q.2)

def Fragment (r : ℕ) (ps : List Formula) :=
  ∀ p ∈ ps, ∃ b j, j ≤ r ∧ FormulaAt b j p

theorem formula_require (s : Prepared W (r+1) K)
    {ps : List Formula} (d : Fragment (r+1) ps) :
    Require W K (r+1) (fun t => ∀ p ∈ ps, Accurate W p t) := by
  refine Require.for_list s.toWorking (Accurate W) ps ?_
  intro p m
  obtain ⟨_,_,h,g⟩ := d _ m
  exact g.accurate s h

theorem high_reflection (s : Prepared W (r+1) K) (t : W.has a)
    {ps : List Formula} (d : Fragment (r+1) ps)
    {G : Obj D → Prop} (g : Require W K (r+1) G) :
    ∃ S, W.has (ordinal S) ∧ High W K (ordinal S) ∧ Sub a (level S) ∧ G (level S) ∧
      ∀ p ∈ ps, ∀ σ, (∀ i, Inside S (σ i)) → (Holds W σ p ↔ HoldsSet (level S) σ p) := by
  obtain ⟨S,h,k,l,m,v⟩ := (g.and s.toWorking (formula_require s d)).high s t
  exact ⟨_,h,k,l,m,fun _ q _ a => v _ q (level_trans S) _ fun _ =>
    (mem_level _ _).mpr (a _)⟩

#print axioms high_reflection
end GapStudy.ThreeSort.Local.Obj
