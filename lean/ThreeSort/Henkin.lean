import ThreeSort.Arithmetic
import ThreeSort.Representation

/-! Adequacy for arbitrary extensional Henkin models. Minima range
over existing sets in the model. All transfers preserve the declared
domain, the actual comparison index and the arithmetic base. -/
namespace GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula
variable {M : Model}

def Numeric (M : Model) := ModelOf paBase M.pred (Reals M)

theorem low_iff (M : Model) (p : Formula) :
    (∀ ρ : Env M, (embed p id id).eval ρ) ↔ Valid M.pred (Reals M) p := by
  constructor
  · intro u σ η t
    obtain ⟨r,e⟩ := Classical.axiomOfChoice (show ∀ j, ∃ x, setOfReal M x = η j from t)
    obtain ⟨c⟩ := M.fam
    let v : Env M := ⟨σ,r,fun _ => c⟩
    have g : setOfReal M ∘ (v.r ∘ id) = η := funext e
    have a := (embed_eval p id id v).mp (u v)
    rw [g] at a
    exact a
  intro u ρ
  exact (embed_eval p id id ρ).mpr (u _ _ (fun j => ⟨ρ.r j,rfl⟩))

theorem lift_back (M : Model) (p : Formula) :
    Valid (Tagged.assign M) (fun _ => True) (liftFormula p) ↔ Valid M.pred (Reals M) p :=
  (Tagged.statement_back M _).trans (low_iff M p)

theorem base_back (h : Numeric M) : ∀ p ∈ base, Valid (Tagged.assign M) (fun _ => True) p := by
  rintro _ ⟨p,l,rfl⟩
  exact (lift_back M p).mpr (h.base _ l)

theorem T_back {d : ℕ} (t : LevelCA M d) :
    ∀ p ∈ Tagged.T d, Valid (Tagged.assign M) (fun _ => True) p := by
  letI := Tagged.inhab M
  exact (Tagged.T_models ⟨fun _ => False,trivial⟩).mpr
    ⟨Tagged.sorted M,((Tagged.iso M).level_ca d).mpr t⟩

theorem Z_back (t : FullCA M) :
    ∀ p ∈ Tagged.Z, Valid (Tagged.assign M) (fun _ => True) p := by
  letI := Tagged.inhab M
  exact (Tagged.Z_models ⟨fun _ => False,trivial⟩).mpr
    ⟨Tagged.sorted M,(Tagged.iso M).full_ca.mpr t⟩

theorem full_iff (p : Full) :
    Derives (calculus base woAll) Tagged.Z (Tagged.statement p) ↔
      ∀ M : Model, Numeric M → FullCA M → ∀ ρ : Env M, p.eval ρ := by
  constructor
  · intro d M b a
    exact (Tagged.statement_back M p).mp (sound d (base_back b) (Z_back a))
  intro t
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne b z
  obtain ⟨h,q⟩ := (Tagged.Z_models ne).mp z
  exact (Tagged.statement_iff h ne p).mpr (t _ ((base_iff h ne).mp b) q)

theorem level_iff (d : ℕ) (p : Full) :
    Derives (calculus base woAll) (Tagged.T d) (Tagged.statement p) ↔
      ∀ M : Model, Numeric M → LevelCA M d → ∀ ρ : Env M, p.eval ρ := by
  constructor
  · intro pr M b a
    exact (Tagged.statement_back M p).mp (sound pr (base_back b) (T_back a))
  intro t
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne b z
  obtain ⟨h,q⟩ := (Tagged.T_models ne).mp z
  exact (Tagged.statement_iff h ne p).mpr (t _ ((base_iff h ne).mp b) q)

/-- The condition says that for each admitted set with at least
one domain point, the intersection with the declared domain has
a least element. This formulation also handles the empty domain. -/
def HasMin (M : Model) (q : Declared.Order) : Prop :=
  ∀ X : M.R, (∃ x, Descent.inside M.pred q.dom x ∧ M.lower x X) →
    ∃ x, Descent.inside M.pred q.dom x ∧ M.lower x X ∧
      ∀ y, Descent.inside M.pred q.dom y → M.pred q.rel y x → ¬M.lower y X

def WO (M : Model) (q : Declared.Order) : Prop :=
    IsStrictTotalOrder {x // Descent.inside M.pred q.dom x}
      (fun x y => M.pred q.rel x.val y.val) ∧ HasMin M q

theorem min_iff (m : Numeric M) (q : Declared.Order) :
    HasMin M q ↔ Descent.OnDomain M.pred (Reals M) q.dom q.rel := by
  letI := M.num
  have comp (X : M.R) : ∃ Y : M.R, ∀ i, M.lower i Y ↔ ¬ M.lower i X := by
    have v : Reals M (setOfReal M X) := ⟨X,rfl⟩
    obtain ⟨Y,e⟩ := m.closed v (Definable.predicate M.pred (setOfReal M X)).neg
    exact ⟨Y,fun i => Iff.of_eq (congrFun e i)⟩
  constructor
  · rintro low _ ⟨X,rfl⟩ prog x dx
    change M.lower x X
    by_contra u
    obtain ⟨Y,r⟩ := comp X
    obtain ⟨i,di,h,l⟩ := low Y ⟨x,dx,(r _).mpr u⟩
    exact (r i).mp h (prog i di fun j dj lt => not_not.mp fun z => l j dj lt ((r j).mpr z))
  intro ti X u
  obtain ⟨Y,r⟩ := comp X
  by_contra no
  obtain ⟨x,dx,px⟩ := u
  apply (r x).mp _ px
  apply ti _ ⟨Y,rfl⟩ _ x dx
  intro z dz ih
  exact (r z).mpr fun e => no ⟨z,dz,e,fun y d l => (r y).mp (ih y d l)⟩

theorem WO_iff (m : Numeric M) (q : Declared.Order) :
    Valid M.pred (Reals M) (Descent.declaredWO q.dom q.rel) ↔ WO M q := by
  letI := M.num
  rw [WO,min_iff m]
  constructor
  · intro a
    obtain ⟨x⟩ := M.num
    obtain ⟨P,e⟩ := m.existsSet
    exact (Descent.declared_real m _ _).mp (a (fun _ => x) (fun _ => P) (fun _ => e))
  exact fun b _ _ _ => (Descent.declared_real m _ _).mpr b

theorem full_WO (q : Declared.Order) :
    derives Tagged.Z q ↔ ∀ M : Model, Numeric M → FullCA M → WO M q := by
  let p := Descent.declaredWO q.dom q.rel
  refine (full_iff (.low (embed p id id))).trans ?_
  exact forall_congr' fun M => forall_congr' fun h => forall_congr' fun _ =>
    (low_iff M p).trans (WO_iff h q)

theorem level_WO (d : ℕ) (q : Declared.Order) :
    derives (Tagged.T d) q ↔ ∀ M : Model, Numeric M → LevelCA M d → WO M q := by
  let p := Descent.declaredWO q.dom q.rel
  refine (level_iff d (.low (embed p id id))).trans ?_
  exact forall_congr' fun M => forall_congr' fun h => forall_congr' fun _ =>
    (low_iff M p).trans (WO_iff h q)

#print axioms full_iff
#print axioms level_iff
#print axioms min_iff
#print axioms full_WO
#print axioms level_WO
end GapStudy.ThreeSort.Arithmetic
