import ZThree.StageLimit

/-!
The size of a stage agrees with that of its ordinal whenever
the index set can encode ordered pairs. In particular, every stage
strictly below the internal first uncountable ordinal is countable.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {S T : Space D} {r : ℕ} {μ κ a : Obj D}

def Swept (W : Scope D) (μ x : Obj D) := ∃ g, W.has g ∧ Sweep μ x g

theorem swept_grade (p : W.has μ) :
    Grade W false 1 (OneArg D) (Swept W μ) := by
  have q : Plain W (extra (OneArg D)) (fun x => Sweep μ x.1 x.2) := by
    intro V e Y υ π m
    exact (Mark.const (e p)).sweep (m.pull (Mark.id V).fst) (m.pull (Mark.snd _ _))
  exact Grade.sig.mpr ⟨_,q.grade _ _,fun _ _ => Iff.rfl⟩

theorem swept_iff (S : Space D) : Swept W μ (ordinal S) ↔ Covers W μ (level S) :=
  exists_congr fun _ => and_congr Iff.rfl (sweep_iff (level_order _))

theorem named_cover (s : Schemas W (r+1)) (n : TwoIndices μ) (p : Pairable W μ)
    (v : W.has (ordinal S)) (c : Covers W μ (ordinal S)) :
    Covers W μ (level S) := by
  obtain ⟨b,_,e⟩ := (s.rules 1 (by omega)).sep (swept_grade p.1).neg (Scope.adj v v)
  by_contra a
  have t := (e _).mpr ⟨self_adj (ordinal S),fun h => a ((swept_iff _).mp h)⟩
  obtain ⟨x,m,l⟩ := regular b ⟨_,t⟩
  obtain ⟨h,q⟩ := (e _).mp m
  obtain ⟨T,rfl⟩ := all_ordinals (member_ord (ord_adj (ordinal_ord S)) h)
  have u := Scope.down (Scope.adj v v) h
  have d : Covers W μ (ordinal T) := by
    rcases (mem_adj _ _ _).mp h with k|k
    · exact c.sub ((ordinal_ord _).1 _ k)
    exact k.symm ▸ c
  have prev (A : Space D) (t : A < T) : Covers W μ (level A) := by
    have y := ordinal_lt.mpr t
    exact (swept_iff _).mp (not_not.mp fun f =>
      l _ y ((e _).mpr ⟨(ord_adj (ordinal_ord S)).1 _ h _ y,f⟩))
  refine q ((swept_iff _).mpr ?_)
  by_cases k : ∃ i, T.h.has i
  · by_cases g : Limit T
    · exact limit_cover s p g u d prev
    have y : ∃ i, T.h.has i ∧ ∀ j, T.h.has j → ¬T.h.lt i j := by
      by_contra! h
      exact g ⟨k,h⟩
    obtain ⟨i,b,r⟩ := y
    have t := at_lt b
    have m := level_eq (T:=(T.atPoint i).next) (last_eq b r)
    have w := Scope.lower_level u
    rw [m] at w ⊢
    exact coded_cover n p (Scope.lower_level (Scope.down u (ordinal_lt.mpr t))) w (prev _ t)
  refine (Covers.refl p.1).sub ?_
  intro y l
  obtain ⟨j,rfl⟩ := (mem_level _ _).mp l
  obtain ⟨i,g⟩ := birth j
  exact (k ⟨_,g.1⟩).elim

theorem level_coverage (s : Schemas W (r+1)) (n : TwoIndices μ) (p : Pairable W μ)
    (v : W.has (ordinal S)) :
    Covers W μ (level S) ↔ Covers W μ (ordinal S) :=
  ⟨fun c => c.sub fun _ m => (mem_level _ _).mpr ((mem_ordinal _ _).mp m).1,
    named_cover s n p v⟩

theorem Working.countable_stage (h : Working W (r+1) κ) (l : mem (ordinal S) κ) :
    Countable W (level S) :=
  named_cover h.schemas (omega_indices _) h.numbers.pairable (Scope.down h.first.1 l) (h.small l)

theorem Working.countable_below (h : Working W (r+1) (ordinal S)) (l : Inside S a) :
    Countable W a := by
  obtain ⟨T,k,m⟩ := earlier_stage h.is_limit l
  exact (h.countable_stage (ordinal_lt.mpr k)).sub fun _ n => (mem_level _ _).mpr (m.down n)

#print axioms named_cover
#print axioms Working.countable_below
end GapStudy.ThreeSort.Local.Obj
