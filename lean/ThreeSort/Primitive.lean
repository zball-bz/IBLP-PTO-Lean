import ThreeSort.Standard

/-! Strictly primitive presentations. The domain is a diagonal test.
Both indices are search-free Boolean programs. No single equality
between this spectrum and the wider recursive spectrum is assumed. -/
namespace GapStudy.ThreeSort.Arithmetic.Primitive
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap GapStudy.Fragments Nat.Partrec
open scoped Classical

def Decision (c : Code) (L : ℕ → ℕ → Prop) :=
  NoSearch c ∧ ∀ x y, c.eval (Nat.pair x y) = Part.some (if L x y then 1 else 0)

theorem decision_exists {L : ℕ → ℕ → Prop} (h : PrimrecRel L) : ∃ c, Decision c L := by
  obtain ⟨c,u,e⟩ := compile_test (h.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
  exact ⟨c,u,fun x y => by rw [e];simp⟩

theorem Decision.exact {c : Code} {L : ℕ → ℕ → Prop} (t : Decision c L) :
    standard (indexOf c) = L := by
  rw [standard_index]
  funext x y
  apply propext
  change (∃ k, 1 ∈ Code.evaln k c (Nat.pair x y)) ↔ _
  rw [← Code.evaln_complete,t.2,Part.mem_some_iff]
  by_cases h : L x y <;> simp [h]

structure Presented where
  domain : ℕ → Prop
  relation : ℕ → ℕ → Prop
  domain_pr : PrimrecPred domain
  relation_pr : PrimrecRel relation
  domain_code : Code
  relation_code : Code
  domain_test : Decision domain_code (fun x _ => domain x)
  relation_test : Decision relation_code relation
  well : IsWellOrder {x // domain x} (fun x y => relation x.val y.val)

theorem exists_for (P : ℕ → Prop) (L : ℕ → ℕ → Prop) (p : PrimrecPred P) (l : PrimrecRel L)
    (w : IsWellOrder {x // P x} (fun x y => L x.val y.val)) :
    ∃ q : Presented, q.domain = P ∧ q.relation = L := by
  have h : PrimrecRel (fun x (_ : ℕ) => P x) := p.comp Primrec.fst
  obtain ⟨d,t⟩ := decision_exists h
  obtain ⟨r,u⟩ := decision_exists l
  exact ⟨⟨P,L,p,l,d,r,t,u,w⟩,rfl,rfl⟩

namespace Presented
variable (q : Presented)

theorem domain_eq : Descent.inside standard (some (indexOf q.domain_code)) = q.domain := by
  funext x
  rw [Descent.inside,q.domain_test.exact]

theorem restricted_pr : PrimrecPred (fun z : ℕ × ℕ =>
    Descent.restrict standard (some (indexOf q.domain_code)) (indexOf q.relation_code) z.1 z.2) := by
  unfold Descent.restrict
  rw [q.domain_eq,q.relation_test.exact]
  exact (q.domain_pr.comp Primrec.fst).and ((q.domain_pr.comp Primrec.snd).and
    (q.relation_pr.comp Primrec.fst Primrec.snd))

def declared : Declared.Order where
  dom := some (indexOf q.domain_code)
  rel := indexOf q.relation_code
  domain_dec := q.domain_eq.symm ▸ q.domain_pr.computablePred
  edge_dec := q.restricted_pr.computablePred
  wo := by
    rw [q.domain_eq,q.relation_test.exact]
    exact q.well

noncomputable def otp := @Ordinal.type {x // q.domain x} (fun x y => q.relation x.val y.val) q.well

theorem same_type : q.declared.otp = q.otp := by
  letI := q.declared.wo
  letI := q.well
  let e : (fun x y : {x // Descent.inside standard q.declared.dom x} =>
      standard q.declared.rel x.val y.val) ≃r
      (fun x y : {x // q.domain x} => q.relation x.val y.val) :=
    ⟨Equiv.subtypeEquivRight (fun x => Iff.of_eq (congrFun q.domain_eq x)),by
      intro x y
      change q.relation x.val y.val ↔ standard (indexOf q.relation_code) x.val y.val
      rw [q.relation_test.exact]⟩
  exact e.ordinalType_congr

end Presented

noncomputable def reading := Tagged.reading base woAll
  (fun q : Presented => wo q.declared) Presented.otp

theorem fragments : size reading Tagged.Z = ⨆ j, size reading (Tagged.T (j+1)) :=
  Tagged.supremum _ _ _ _

theorem below_recursive (B : Set Formula) :
    size reading B ≤ size convention B := by
  apply GapStudy.Fragments.upper
  intro q h
  exact q.same_type.ge.trans (instance_le convention (q:=q.declared) h)

theorem calibrated (j : ℕ) (a : A reading (Tagged.T (j+1)) (point j))
    (b : B reading (Tagged.T (j+1)) (point j)) :
    size reading (Tagged.T (j+1)) = IBLP.Shift.R (point j) :=
  sharp reading (T:=fun i => Tagged.T (i+1)) j a b

/-- One can also work with primitive lower witnesses and a broader
recursive upper bound, without converting every upper-bound proof. -/
theorem mixed (j : ℕ) (a : A reading (Tagged.T (j+1)) (point j))
    (b : B convention (Tagged.T (j+1)) (point j)) :
    size reading (Tagged.T (j+1)) = IBLP.Shift.R (point j) ∧
    size convention (Tagged.T (j+1)) = IBLP.Shift.R (point j) := by
  have l := lower reading (IBLP.WF030.sound030.next (j+2)) a
  have u := GapStudy.Fragments.upper convention (T:=Tagged.T (j+1)) (fun q h => (b q h).le)
  have m := below_recursive (Tagged.T (j+1))
  exact ⟨le_antisymm (m.trans u) l,le_antisymm u (l.trans m)⟩

theorem total_mixed
    (l : ∀ j, ∃ k, A reading (Tagged.T (k+1)) (point j))
    (u : ∀ k q, derives (Tagged.T (k+1)) q →
      ∃ i, q.otp ≤ IBLP.Shift.R (point i)) :
    size reading Tagged.Z = IBLP.Shift.R IBLP.D ∧
    size convention Tagged.Z = IBLP.Shift.R IBLP.D := by
  have hi : size convention Tagged.Z = IBLP.Shift.R IBLP.D := by
    apply total_if _ u
    intro j
    obtain ⟨k,b⟩ := l j
    refine ⟨k,fun n => ?_⟩
    obtain ⟨q,d,c⟩ := b n
    exact ⟨q.declared,d,c.trans_eq q.same_type.symm⟩
  have lo : IBLP.Shift.R IBLP.D ≤ size reading Tagged.Z := by
    rw [levels_cofinal,fragments]
    apply ciSup_le
    intro j
    obtain ⟨k,h⟩ := l j
    exact (lower reading (IBLP.WF030.sound030.next (j+2)) h).trans
      (le_ciSup Ordinal.bddAbove_of_small k)
  exact ⟨le_antisymm ((below_recursive _).trans_eq hi) lo,hi⟩

#print axioms total_mixed
#print axioms decision_exists
#print axioms exists_for
#print axioms Presented.same_type
#print axioms fragments
#print axioms below_recursive
#print axioms calibrated
#print axioms mixed
end GapStudy.ThreeSort.Arithmetic.Primitive
