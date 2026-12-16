import ZThree.Regular

/-!
The ordinal cut determined by a stage is available in the next stage.
The operation preserves and reflects the strict comparison of heights.
-/
namespace GapStudy.ThreeSort.Local
open Function
variable {M : Model} {B : Alphabet M} {A H : Height B} {D : Basis M}
    {S T : Space D} {x y z : Obj D}

namespace Height
theorem succ_le (t : LevelCA M 1) : Le A.succ H ↔ Lt A H := by
  refine ⟨A.strict_succ.le_trans,fun u => le_of_cuts t ?_⟩
  intro x h
  rcases (A.succ_has _).mp h with rfl|⟨i,g,rfl⟩
  · exact A.successor_cut.2.lt_trans u
  have p : A.succ.lt (lift B i) (tip B) := (A.succ_order _ _).mpr (lift_below g)
  exact (cut_mono h A.has_tip p).trans (A.successor_cut.2.lt_trans u)

theorem lt_succ (t : LevelCA M 1) : Lt H A.succ ↔ Le H A := by
  rw [←below_iff t,succ_le t,←below_iff t,not_not]

end Height

namespace Space
theorem next_le : S.next ≤ T ↔ S < T := Height.succ_le D.t
theorem lt_next : S < T.next ↔ S ≤ T := Height.lt_succ D.t
theorem lt_iff : S < T ↔ ¬T ≤ S := (Height.below_iff D.t).symm
theorem le_iff : S ≤ T ↔ ¬T < S := by rw [lt_iff,not_not]
theorem next_mono (p : S ≤ T) : S.next ≤ T.next := next_le.mpr (lt_next.mpr p)
end Space

namespace Obj
variable {σ : ℕ → Obj D}

theorem on_trans (i : ℕ) (h : Inside S (σ i)) :
    On S σ (Clause.trans i) ↔ Trans (σ i) := by
  simp (disch:=omega) only [Clause.trans,on_all,on_imp,On,update_self,update_of_ne]
  exact ⟨fun p x m y n => p x (h.down m) m y ((h.down m).down n) n,
    fun p x _ m y _ n => p x m y n⟩

theorem on_ordinal (i : ℕ) (h : Inside S (σ i)) :
    On S σ (Clause.ordinal i) ↔ Ordinal (σ i) := by
  rw [Clause.ordinal,On,on_trans _ h,on_all]
  refine and_congr Iff.rfl ?_
  simp (disch:=omega) only [on_imp,On,update_self,update_of_ne]
  have u (x : Obj D) (t : Inside S x) :
      On S (update σ (i+1) x) (Clause.trans (i+1)) ↔ Trans x := by
    rw [on_trans _ (by simpa using t),update_self]
  exact ⟨fun p x m => (u x (h.down m)).mp (p x (h.down m) m),
    fun p x t m => (u x t).mpr (p x m)⟩

variable [Adequate D]
noncomputable section
theorem ordinal_exists (S : Space D) :
    ∃ y, Inside S.next y ∧ ∀ z, mem z y ↔ Inside S z ∧ Ordinal z := by
  by_cases u : ∃ x, Inside S x
  · obtain ⟨x,v⟩ := u
    obtain ⟨y,k,t⟩ := realize (p:=Clause.ordinals) (Adequate.basis _ (by decide)) v v
    exact ⟨y,k,fun z => (t z).trans (and_congr_right fun h =>
      on_ordinal (σ:=values z x x) 0 h)⟩
  refine ⟨level S,level_in _,fun z => (mem_level S z).trans ?_⟩
  exact ⟨fun h => (u ⟨_,h⟩).elim,And.left⟩

def ordinal (S : Space D) := (ordinal_exists S).choose

theorem ordinal_in (S : Space D) : Inside S.next (ordinal S) := (ordinal_exists S).choose_spec.1

theorem mem_ordinal (S : Space D) (z : Obj D) :
    mem z (ordinal S) ↔ Inside S z ∧ Ordinal z := (ordinal_exists S).choose_spec.2 z

theorem ordinal_ord (S : Space D) : Ordinal (ordinal S) := by
  constructor
  · intro x m y n
    obtain ⟨u,o⟩ := (mem_ordinal _ _).mp m
    exact (mem_ordinal _ _).mpr ⟨u.down n,member_ord o n⟩
  exact fun _ m => ((mem_ordinal _ _).mp m).2.1

theorem ordinal_out (S : Space D) : ¬ Inside S (ordinal S) := fun l =>
  no_self _ ((mem_ordinal _ _).mpr ⟨l,ordinal_ord _⟩)

theorem inside_ordinal : Inside T (ordinal S) ↔ S < T :=
  ⟨fun h => Space.lt_iff.mpr (fun b => ordinal_out _ (h.up b)),
    fun b => (ordinal_in S).up (Space.next_le.mpr b)⟩

theorem ordinal_lt : mem (ordinal S) (ordinal T) ↔ S < T :=
  (mem_ordinal T _).trans ((and_iff_left (ordinal_ord S)).trans inside_ordinal)

theorem ordinal_eq : ordinal S=ordinal T ↔ Height.Eqv S.h T.h := by
  constructor
  · intro h
    constructor
    · exact Space.le_iff.mpr (fun k => no_self _ (h ▸ ordinal_lt.mpr k))
    exact Space.le_iff.mpr (fun k => no_self _ (h ▸ ordinal_lt.mpr k))
  rintro ⟨a,b⟩
  refine extensional fun z => ?_
  rw [mem_ordinal,mem_ordinal]
  exact and_congr ⟨fun e => e.up a,fun e => e.up b⟩ Iff.rfl

end
#print axioms ordinal_ord
#print axioms ordinal_lt
#print axioms ordinal_eq
end Obj
end GapStudy.ThreeSort.Local
