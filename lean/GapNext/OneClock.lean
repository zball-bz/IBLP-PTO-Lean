import GapNext.WeakExact

/-! Packing the domain and the edge set into one real gives the literal single-real clock.
The output can be required to be empty at all unused addresses. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

open Local
open SetTree (Term)
variable (B : Local.Ground M)

def Single :=
  ∀ r : M.R, Clock B (B.col r B.zero) (B.col r B.one) →
    ∀ (p : Low) (ρ : ThreeSort.Env M), ∃ F, Solution B (B.col r B.zero) (B.col r B.one) p ρ F

theorem unpack_clock (I E : M.R) :
    B.col (B.pair I E) B.zero=I ∧ B.col (B.pair I E) B.one=E :=
  ⟨M.real_ext fun i => (B.col_mem _ _ i).trans (B.left I E i),
   M.real_ext fun i => (B.col_mem _ _ i).trans (B.right I E i)⟩

theorem single_iff : Single B ↔ Scheme B := by
  refine ⟨?_,fun h r => h _ _⟩
  intro d I E
  have a := d (B.pair I E)
  rw [(unpack_clock B I E).1,(unpack_clock B I E).2] at a
  exact a

def Clean (I : M.R) (F : M.F) :=
  ∀ z, M.upper z F → ∃ i x, M.lower i I ∧ address B i x=z

def StrictSingle :=
  ∀ r : M.R, Clock B (B.col r B.zero) (B.col r B.one) →
    ∀ (p : Low) (ρ : ThreeSort.Env M),
      ∃ F, Clean B (B.col r B.zero) F ∧ Solution B (B.col r B.zero) (B.col r B.one) p ρ F

variable {B} {I E : M.R} {p : Low} {F T : M.F}
theorem Solution.clean (h : Solution B I E p ρ F) :
    ∃ G, Clean B I G ∧ Solution B I E p ρ G := by
  let P (z : M.R) := M.upper z F ∧ ∃ i x, M.lower i I ∧ address B i x=z
  have d : Simple (realCtx M) P := by
    refine Simple.and (Simple.elem (realId M) (Term.const _)) ?_
    refine exN ?_
    intro Y Δ π m i l
    refine exR ?_
    intro Z Θ σ a x k
    exact (Simple.mem (a.num l) (Term.const I)).and
      ((((Local.num (a.num l)).numeral B).pair B (Local.real k)).eq
        (Local.real ((m.trans a).real (realId M))))
  obtain ⟨G,e⟩ := d.realizeR B.low
  refine ⟨G,fun _ t => ((e _).mp t).2,fun i m => ?_⟩
  obtain ⟨T,r,q⟩ := h i m
  refine ⟨T,?_,?_⟩
  · intro z
    rw [r,e]
    exact ⟨fun ⟨s,t⟩ => ⟨⟨s,by obtain ⟨j,a,_,x,l⟩ := t;exact ⟨j,x,a,l⟩⟩,t⟩,
      fun ⟨⟨s,_⟩,t⟩ => ⟨s,t⟩⟩
  intro x
  exact (e _).trans ((and_iff_left ⟨i,x,m,rfl⟩).trans (q x))

theorem strict_iff (B : Local.Ground M) : StrictSingle B ↔ Scheme B := by
  rw [←single_iff]
  constructor
  · intro h r s p ρ
    obtain ⟨F,_,w⟩ := h r s p ρ
    exact ⟨_,w⟩
  intro h r s p ρ
  obtain ⟨F,w⟩ := h r s p ρ
  exact w.clean

#print axioms single_iff
#print axioms strict_iff
end GapStudy.GapNext.Weak

