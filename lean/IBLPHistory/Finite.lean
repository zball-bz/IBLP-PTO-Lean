import IBLPHistory.NoSearch

/-! Finitary discharge of all ordinary arithmetical truths for a
formula in an actual three-sorted comprehension fragment. -/
namespace GapStudy.History
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open ThreeSort ThreeSort.Arithmetic

def Extends (s : Set Formula) (M : ThreeSort.Model) :=
  ∀ q ∈ s, Valid M.pred (Arithmetic.Reals M) q

theorem finite {r : ℕ} {p : Formula}
    (h : ∀ M : ThreeSort.Model, Numeric M → LevelCA M r → TrueArithmetic M →
      Valid M.pred (Arithmetic.Reals M) p) :
    ∃ s : Set Formula, s.Finite ∧ s ⊆ numberTruth ∧
    ∀ M : ThreeSort.Model, Numeric M → LevelCA M r → Extends s M →
      Valid M.pred (Arithmetic.Reals M) p := by
  have d : Derives (calculus base woAll) (Tagged.T r ∪ liftFormula '' numberTruth)
      (liftFormula p) := by
    apply OneY.PairPTO.ACA.Second.complete
    intro N _ W D ne b e
    obtain ⟨i,a⟩ := (Tagged.T_models (d:=r) ne).mp (fun _ z => e _ (.inl z))
    apply (lift_valid i ne _).mpr
    exact h (Tagged.model i) ((base_iff i ne).mp b) a (fun q v =>
      (lift_valid i ne q).mp (e _ (.inr ⟨q,v,rfl⟩)))
  obtain ⟨t,v,sub,proof⟩ := d.support
  let G := {q // q ∈ t ∩ liftFormula '' numberTruth}
  have pre : ∀ z : G, ∃ q, numberTruth q ∧ liftFormula q = z.val := fun z => z.property.2
  choose g e using pre
  letI : Finite G := v.inter_of_left _
  refine ⟨Set.range g,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (e z).1
  intro M m h good
  have ok : ∀ q ∈ t, Valid (Tagged.assign M) (fun _ => True) q := by
    intro q w
    rcases sub w with l|a
    · exact T_back h _ l
    let z : G := ⟨q,w,a⟩
    rw [show q = liftFormula (g z) from (e z).2.symm]
    exact (lift_back M _).mpr (good _ ⟨z,rfl⟩)
  exact (lift_back M _).mp (sound proof (base_back m) ok)

theorem finite_induction {r : ℕ} {Q : Presentation}
    (h : ∀ M : ThreeSort.Model, Numeric M → LevelCA M r → TrueArithmetic M →
      Induct (Arithmetic.Reals M) (M.pred (indexOf Q.index))) :
    ∃ s : Set Formula, s.Finite ∧ s ⊆ numberTruth ∧
    ∀ M : ThreeSort.Model, Numeric M → LevelCA M r → Extends s M →
      Induct (Arithmetic.Reals M) (M.pred (indexOf Q.index)) := by
  obtain ⟨s,b,c,d⟩ := finite (p:=inductionOn (indexOf Q.index)) (r:=r)
    (fun M m a h' => induction_valid (h M m a h'))
  refine ⟨s,b,c,?_⟩
  intro M m a h'
  obtain ⟨x⟩ := M.num
  obtain ⟨Y,e⟩ := m.existsSet
  exact (real_inductionOn _ _ _).mp (d M m a h' (fun _ => x) (fun _ => Y) (fun _ => e))

#print axioms finite
#print axioms finite_induction
end GapStudy.History
