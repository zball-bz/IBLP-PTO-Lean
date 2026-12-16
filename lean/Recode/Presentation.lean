import Recode.Time
import IBLPHistory.Guard

namespace GapStudy.Recode
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap ThreeSort.Arithmetic.Primitive
variable (P : Presentation)

noncomputable def iso : (fun i j : {x // valid P x} => before P i.val j.val) ≃r P.lt where
  toEquiv := Equiv.ofBijective (fun i => i.val.unpair.1)
    ⟨fun _ _ e => Subtype.ext (unique P (Subtype.property _) (Subtype.property _) e),
      fun x => let ⟨i,u,v⟩ := onto P x; ⟨⟨i,u⟩,v⟩⟩
  map_rel_iff' := fun {i j} => (before_iff _ i.property j.property).symm

theorem full_domain (P : Presentation) : ∃ T : Presented, T.domain = valid P ∧
    T.relation = before P ∧ P.otp=T.otp := by
  letI := P.wo
  obtain ⟨T,d,e⟩ := exists_for _ _ (valid_pr P) (before_pr P) (iso P).toRelEmbedding.isWellOrder
  refine ⟨T,d,e,?_⟩
  have q : (fun i j : {x // T.domain x} => T.relation i.val j.val) ≃r P.lt := by
    rw [d,e]
    exact iso P
  letI := T.well
  exact q.ordinalType_congr.symm

variable (T : Presented)

theorem full_pr : PrimrecRel T.declared.full.lt := by
  have d : PrimrecPred (Descent.inside standard T.declared.dom) := by
    rw [show Descent.inside standard T.declared.dom = T.domain from T.domain_eq]
    exact T.domain_pr
  have e : PrimrecRel (standard T.declared.rel) := by
    rw [show standard T.declared.rel = T.relation from T.relation_test.exact]
    exact T.relation_pr
  have l : PrimrecRel (standard lessIndex) := by rw [standard_less]; exact Primrec.nat_lt
  exact ((d.comp Primrec.fst).not.and ((d.comp Primrec.snd).not.and l)).or
    ((d.comp Primrec.snd).and ((d.comp Primrec.fst).not.or e))

noncomputable def padded : Presentation :=
  Presentation.family (fun _ => T.declared.full.lt) ((full_pr T).comp
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (fun _ => T.declared.full.wo) 0

theorem no_search : NoSearch (padded T).index := Presentation.family_noSearch _ _ _ _

theorem le_padded : T.otp ≤ (padded T).otp := T.same_type.symm.trans_le T.declared.bound

theorem read {N : Type} {W : ℕ → N → N → Prop} {Y : N → Prop} (t : Transfer standard W Y) :
    W (indexOf (padded T).index) = Declared.padded W T.declared.dom T.declared.rel := by
  rw [← T.declared.agreement t]
  exact Second.Uniform.index_eq t (by rw [standard_order,standard_order]; rfl)

#print axioms full_domain
#print axioms read
end GapStudy.Recode
