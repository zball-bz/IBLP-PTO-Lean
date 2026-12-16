import YCompare.Root

/-! Concrete comparison by simulation, in two independent directions.
The child of a translated source may be reached in several target
steps. No bound on the number of steps occurs. -/
namespace YCompare
open IBLP IBLP.WF030 IBLP.Shift OneY.Numeric
open OneY.PairPTO (rho rho_lt_iff rho_le_of_path below_rho generatedOrder)
open Ordinal
variable {s t : GeneratedExpr} {X Y : Diagram}

def child (s : GeneratedExpr) (n : ℕ) : GeneratedExpr :=
  ⟨OneY.Numeric.expand s.val n,by
    obtain ⟨k,p⟩ := s.property
    exact ⟨k,p.tail n⟩⟩

theorem lower_child (h : s.val.values ≠ []) (n : ℕ) : rho (child s n) < rho s :=
  (typein_lt_typein GeneratedLt).mpr (expand_lt _ n h)

theorem source_step {a : Ordinal.{0}} (h : a < rho s) :
    s.val.values ≠ [] ∧ ∃ n, a ≤ rho (child s n) := by
  obtain ⟨t,rfl,p⟩ := below_rho h
  rcases (path_of_strictDescent p).eq_or_first_step with e|⟨u,j,q⟩
  · exact (h.ne (congrArg rho (Subtype.ext e))).elim
  obtain ⟨ne,n,rfl⟩ := step_iff_nonempty.mp j
  exact ⟨ne,n,rho_le_of_path t _ q⟩

theorem cover_step {a : Ordinal.{0}} (h : Sound X) (q : a < R X) :
    X ≠ [] ∧ ∃ n, a ≤ R (fs X n) := by
  obtain ⟨n,p,ne⟩ := lt_step h q
  refine ⟨ne,n+1,?_⟩
  rw [fs_succ]
  rcases pathCases (Path.ofPrefix (h.nested (show n ≤ n+2 by omega))) with e|d
  · exact e.symm ▸ p
  exact p.trans (des_lt (h.next _) d).le

theorem fs_lt (h : Sound X) (ne : X ≠ []) (n : ℕ) : R (fs X n)<R X := by
  cases n with
  | zero => rw [fs_zero,←IBLP.zero];exact step_lt h ⟨ne,0,rfl⟩
  | succ n => rw [fs_succ];exact step_lt h ⟨ne,_,rfl⟩

section General
variable (Q : GeneratedExpr → Diagram → Prop)

/-- Lower comparison via a relation between source words and actual
physical diagrams. A source step must cause strict target descent. -/
def Forward : Prop :=
  ∀ s X, Q s X → s.val.values ≠ [] → ∀ n,
    ∃ Y, Q (child s n) Y ∧ Descent Y X

/-- Upper comparison with independently chosen, possibly larger word
states at the target child. Strict source descent suffices. -/
def Backward : Prop :=
  ∀ s X, Q s X → X ≠ [] → ∀ n,
    ∃ t, Q t (fs X n) ∧ StrictDescent t.val s.val

theorem read (f : Forward Q) (h : Q s X) (v : Sound X) : rho s ≤ R X := by
  induction s using generatedOrder.wf.induction generalizing X with
  | h s ih =>
    apply le_of_forall_lt
    intro a u
    obtain ⟨ne,n,b⟩ := source_step u
    obtain ⟨Y,p,d⟩ := f _ _ h ne n
    have e : GeneratedLt (child s n) s := (typein_lt_typein _).mp (lower_child ne n)
    have sub : Sound Y := by
      clear p h
      induction d with
      | single step => exact v.ofPath (v.pathOfChild step)
      | tail _ step j => exact j (v.ofPath (v.pathOfChild step))
    exact (b.trans (ih _ e p sub)).trans_lt (des_lt v d)

theorem bound (f : Backward Q) (h : Q s X) (v : Sound X) : R X ≤ rho s := by
  induction s using generatedOrder.wf.induction generalizing X with
  | h s ih =>
    apply le_of_forall_lt
    intro a u
    obtain ⟨ne,n,b⟩ := cover_step v u
    obtain ⟨t,p,d⟩ := f _ _ h ne n
    have l := (rho_lt_iff _ _).mpr d
    exact (b.trans (ih _ ((typein_lt_typein _).mp l) p (v.ofPath (fs_path v _)))).trans_lt l
end General

namespace Flat

def realizes (s : GeneratedExpr) (X : Diagram) := UnitHeight s.val ∧ draw s.val=X

theorem noEmpty (s : GeneratedExpr) : draw s.val ≠ [] ↔ s.val.values ≠ [] :=
  by simp only [←List.length_pos_iff,draw_length]

theorem forward : Forward realizes := by
  rintro s _ ⟨u,rfl⟩ ne n
  obtain ⟨l,e⟩ := transfer _ u n
  refine ⟨_,⟨l,e⟩,.single ?_⟩
  have m := (noEmpty s).mpr ne
  cases n with
  | zero => rw [fs_zero,←IBLP.zero];exact ⟨m,0,rfl⟩
  | succ j => rw [fs_succ];exact ⟨m,j+2,rfl⟩

theorem backward : Backward realizes := by
  rintro s _ ⟨u,rfl⟩ ne n
  exact ⟨child s n,transfer _ u n,(rho_lt_iff _ _).mp (lower_child ((noEmpty s).mp ne) n)⟩

theorem rank (a : UnitHeight s.val) (b : Sound (draw s.val)) : rho s=R (draw s.val) :=
  le_antisymm (read _ forward ⟨a,rfl⟩ b) (bound _ backward ⟨a,rfl⟩ b)

theorem child_eq (n : ℕ) : rho (child root n) = R (op pair (n+2)) := by
  have s := (sound030.ofPath pair_path).next (n+2)
  have e : draw (child root n).val=op pair (n+2) := (align n).2
  rw [←e] at s ⊢
  exact rank (branch_flat n) s

theorem root_rank : rho root = R pair := by
  have v := sound030.ofPath pair_path
  apply le_antisymm
  · apply le_of_forall_lt
    intro a h
    obtain ⟨_,n,l⟩ := source_step h
    rw [child_eq] at l
    exact l.trans_lt (step_lt v ⟨by decide,_,rfl⟩)
  rw [expand_lim v (by decide)]
  apply ciSup_le
  intro i
  rw [←child_eq]
  exact (lower_child (by rw [root_values];decide) i).le

open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open scoped Ordinal

theorem low_rank : R low = 1 := by
  rw [succ_eq (sound030.ofPath low_path) (by decide) (by decide),show low.dropLast=[] by rfl,
    rank_empty,Order.succ_eq_add_one,zero_add]

theorem epsilon_zero : rho root = epsilonAbove 0 ∧ R pair = epsilonAbove 0 := by
  have h : R pair=epsilonAbove 0 := by
    rw [pair,after_eq (by decide) pair_path,low_rank]
    have a := epsilonAbove_lt 0
    have l : 1 ≤ epsilonAbove 0 := by simpa only [Order.succ_eq_add_one,zero_add] using Order.succ_le_iff.mpr a
    have w : 1 < epsilonAbove 0 := by
      have m := (isNormal_opow one_lt_omega0).monotone l
      rw [opow_one,epsilonAbove_fixed] at m
      exact one_lt_omega0.trans_le m
    exact le_antisymm (epsilonAbove_le w (epsilonAbove_fixed 0))
      (epsilonAbove_le (lt_trans zero_lt_one (epsilonAbove_lt 1)) (epsilonAbove_fixed 1))
  exact ⟨root_rank.trans h,h⟩

#print axioms rank
#print axioms child_eq
#print axioms root_rank
#print axioms epsilon_zero
end Flat
end YCompare
