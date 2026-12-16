import ZThree.LocalMaps

/-!
Every fixed formula has a finite collection of relevant variables.
The closure argument may therefore be specialized to *all*
assignments from the hull, without an enumeration of functions
from the external natural numbers.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} {W : Scope D}
    {A t μ P p : Obj D} {L : Symbols D}

namespace Query
def arity : Query → ℕ
  | .eq i j | .mem i j | .order i j | .relation _ i j => max i j+1
  | .neg q | .ex _ q => q.arity
  | .and q r => max q.arity r.arity

theorem same_force (P A : Obj D) (L : Symbols D) (φ : Query)
    {σ ρ : ℕ → Obj D} (p : Obj D) (h : ∀ i, i < φ.arity → σ i=ρ i) :
    Force P A L σ p φ ↔ Force P A L ρ p φ := by
  induction φ generalizing σ ρ p with
  | eq i j | mem i j | order i j | relation _ i j =>
    rw [Force,Force,h i (by simp [arity]),h j (by simp [arity])]
  | neg _ ih =>
    rw [Force,Force]
    have e := funext fun q => propext (ih q h)
    exact iff_of_eq (congrArg (fun f => Deny P f p) e)
  | and f g ih jh =>
    rw [Force,Force]
    exact and_congr (ih _ (fun _ b => h _ (b.trans_le (le_max_left _ _))))
      (jh _ (fun _ b => h _ (b.trans_le (le_max_right _ _))))
  | ex i φ ih =>
    rw [Force,Force]
    have e (x : Obj D) (j) (g : j < φ.arity) : update σ i x j=update ρ i x j := by
      by_cases t : j=i
      · simp [t]
      rw [update_of_ne t,update_of_ne t,h j g]
    unfold Positive
    exact forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
      exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
        (exists_congr fun x => and_congr Iff.rfl (ih _ (e x))))

theorem same_sat (A : Obj D) (L : Symbols D) (φ : Query)
    {σ ρ : ℕ → Obj D} (p : Obj D) (h : ∀ i, i < φ.arity → σ i=ρ i) :
    Sat A L σ p φ ↔ Sat A L ρ p φ := by
  induction φ generalizing σ ρ with
  | eq i j | mem i j | order i j | relation _ i j =>
    rw [Sat,Sat,h i (by simp [arity]),h j (by simp [arity])]
  | neg _ ih => exact not_congr (ih h)
  | and f g ih jh =>
    exact and_congr (ih (fun _ b => h _ (b.trans_le (le_max_left _ _))))
      (jh (fun _ b => h _ (b.trans_le (le_max_right _ _))))
  | ex i φ ih =>
    have e (x : Obj D) (j) (g : j < φ.arity) : update σ i x j=update ρ i x j := by
      by_cases t : j=i
      · simp [t]
      rw [update_of_ne t,update_of_ne t,h j g]
    exact exists_congr fun x => and_congr Iff.rfl (ih (e x))

end Query

variable [Adequate D]

theorem assignments (s : Setting W A μ) (n : ℕ) :
    ∃ (X : Type) (τ : Input D X) (σ : X → ℕ → Obj D), Track W A τ ∧
      Marked W τ σ ∧ ∀ t (ρ : ℕ → Obj D), (∀ i, mem (ρ i) t) →
        ∃ x, WithinSet t τ x ∧ ∀ i, i<n → σ x i=ρ i := by
  induction n with
  | zero =>
    exact ⟨Obj D,OneArg D,fun x _ => x,.one W _,fun _ => Mark.id W,
      fun _ _ h => ⟨_,.one (h 0),fun _ m => by omega⟩⟩
  | succ n ih =>
    obtain ⟨X,τ,σ,t,h,v⟩ := ih
    refine ⟨_,_,_,t.up s,h.bind n,?_⟩
    intro a ρ k
    obtain ⟨x,m,q⟩ := v a ρ k
    refine ⟨(x,ρ n),m.bind (k _),?_⟩
    intro i l
    by_cases e : i=n
    · simp [e]
    simp only [update_of_ne e]
    exact q _ (by omega)

def Agreement (P A : Obj D) (L : Symbols D) (φ : Query) (t p : Obj D) :=
  ∀ σ : ℕ → Obj D, (∀ j, mem (σ j) t) →
    Settles P (fun r => Query.Force P A L σ r φ) (fun q => Query.Sat t L σ q φ) p

theorem all_assignments (s : Setting W A μ) (v : W.has P) (k : Sub P A)
    (h : Tables W P L) (φ : Query) :
    Achievable W A μ P (Agreement P A L φ) := by
  obtain ⟨X,τ,σ,t,m,u⟩ := assignments s φ.arity
  refine (assertion s v k t m h φ).ready.weaken ?_
  intro a _ _ p _ r ρ f q d z e
  obtain ⟨x,l,i⟩ := u a ρ f
  exact (φ.same_force _ _ _ _ i).symm.trans
    ((r x l q d z e).trans (φ.same_sat _ _ _ i))

theorem meet_list (s : Setting W A μ) (v : W.has P) (k : Sub P A)
    (h : Tables W P L) (ps : List Query) :
    Achievable W A μ P (fun t p => ∀ φ ∈ ps, Agreement P A L φ t p) :=
  Achievable.all_list s (Agreement P A L) ps (fun φ _ => all_assignments s v k h φ)

#print axioms all_assignments
#print axioms meet_list
end GapStudy.ThreeSort.Local.Obj
