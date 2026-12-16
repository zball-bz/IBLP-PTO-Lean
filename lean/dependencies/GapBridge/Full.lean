import GapBridge.UniformExact

/-!
# Quantifying the original reflection matrix

Use the full upstream matrix, including totality and shape. At a numeral
the matrix agrees with the given external scheme. The weaker five-clause
version is used only to interpret the arithmetic sentence in the thin model.
-/
namespace OmegaY.PTO.Gap.Dynamic
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second Raw
open Function
open GOneCalc (slice slice_truth)
open scoped Ordinal

variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop} {P : N → Prop}
  {ρ : ℕ → N} {η : ℕ → N → Prop} {K a e : ℕ}

def instanceBody (K : ℕ) : Formula :=
  .exSet 0 (.exSet 1 (.and (Param.translate K Sentence.body) Sentence.wellFounded))

def allBands (K : ℕ) : Formula := .all 31 (instanceBody K)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
theorem body_safe : Param.boundedSlots Sentence.body = true := by decide +kernel

def Full (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop)
    (K : ℕ) (r : N) (ρ : ℕ → N) :=
  ∃ L, D L ∧ ∃ E, D E ∧
    Sentence.body.Real (Param.vocab W K r L E) (fun _ => False) ρ ∧
      Induct D (Sentence.decode W L)

theorem instance_real (K : ℕ) :
    (instanceBody K).Real W D ρ η ↔ Full W D K (ρ 31) ρ := by
  simp only [instanceBody,Full,Formula.Real,Param.translated _ _ body_safe,Sentence.real_wellFounded,
    update_self,update_of_ne (show (0:ℕ) ≠ 1 by decide)]

theorem numeral_vocab (A : Raw W) (K n : ℕ) (L E : N → Prop) :
    Param.vocab W K (Sentence.num A n) L E = Sentence.language W K (n+1) L E := by
  funext i x y
  by_cases h : i = 6
  · subst i
    change W succIndex (Sentence.num A n) y = W (runIndex (.const (n+1))) x y
    rw [Sentence.graph_const A]
    exact propext ((A.succ_graph _ _).trans eq_comm)
  have e : Sentence.symbols K 0 0 0 i = Sentence.symbols K (n+1) 0 0 i := by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | _+10 => rfl
    | 6 => contradiction
  simp only [Param.vocab,if_neg h,Sentence.language,e]

theorem at_numeral (A : Raw W) (K n : ℕ) (v : ρ 31 = Sentence.num A n) :
    (instanceBody K).Real W D ρ η ↔ (Sentence.scheme K n).Real W D ρ η := by
  rw [instance_real,v,Sentence.scheme,Sentence.real_reflection (fun _ => False)]
  simp only [Full,numeral_vocab A]

theorem standard_full (K : ℕ) (ha : standard a = ParamSum.within K)
    (he : standard e = rel K) (r : ℕ) (ρ : ℕ → ℕ) :
    Sentence.body.Real (slice (spec K a e) standardModel r) (fun _ => False) ρ := by
  let o := IsWellOrder.linearOrder (Fair.Lt K r)
  let d : @Fair.Naming K r ℕ o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  let L := @Sentence.orderSet ℕ o (Equiv.refl _)
  let E := @Sentence.atomSet ℕ o K (r+1) (Equiv.refl _) d.witness
  have hl : Sentence.decode standard L = fun x y => standard a (standardModel.pair r x) y := by
    rw [ha]
    funext x y
    apply propext
    rw [Sentence.decode_eq standardModel,show standardModel.pair = Nat.pair from rfl]
    simp only [ParamSum.within,BlockSum.within,L,Sentence.orderSet,Nat.unpair_pair]
    rfl
  have hh : Sentence.decode standard E = fun x y => standard e (standardModel.pair r x) y := by
    rw [he]
    funext x y
    apply propext
    rw [Sentence.decode_eq standardModel,show standardModel.pair = Nat.pair from rfl]
    simp only [E,Sentence.atomSet,rel,Nat.unpair_pair]
    change (∃ m, (Fair.atTime K r m).Held x.unpair.1
      (mapKey (Equiv.refl ℕ) (Sentence.key (Equiv.refl ℕ) K x.unpair.2)) y.unpair.1 y.unpair.2) ↔ _
    rw [Sentence.numericKey_eq]
    rfl
  have same := numeral_vocab standardModel K r L E
  rw [Sentence.num_nat] at same
  rw [slice_eq standardModel K r hl hh,same]
  exact ((Sentence.std K (r+1) L E).real_body _).mpr
    (@Sentence.laws_of_bands ℕ o K (r+1) L E (Equiv.refl ℕ)
      (@Sentence.names_order ℕ o (Equiv.refl ℕ)) d.witness
      (@Sentence.names_table ℕ o K (r+1) (Equiv.refl _) d.witness))

theorem weaker (A : Raw W) (v : Valid W D (allBands K)) :
    Valid W D (Param.statement K) := by
  intro σ τ h
  apply (Param.real_statement A K).mpr
  intro r
  have f := (instance_real K).mp ((Formula.real_all _ _).mp (v σ τ h) r)
  rw [update_self] at f
  obtain ⟨L,l,E,b,body,ti⟩ := f
  have good := ((Param.reading A K r L E).real_body _).mp body
  exact ⟨L,l,E,b,⟨good.irrefl,good.trans,good.seed,good.weaken,good.reflect⟩,ti⟩

theorem full_upper (K : ℕ) :
    epsilonAbove (b (K+1)) ∈ upperBounds (spectrum aca₀ {allBands K}) := by
  have le : ω ≤ b (K+1) := (omega_otp (Fair.Sum.presentation K)).trans_eq (sum_type K)
  rintro _ ⟨T,p,rfl⟩
  apply obstruction pa_correct le T p
  rintro M _ eq
  rw [Set.mem_singleton_iff.mp eq]
  letI := M.inhabited
  have model : ModelOf numberTruth M.W (Definable M.W M.P) :=
    ⟨⟨M.P,Definable.predicate _ _⟩,base_valid truth_correct M le⟩
  obtain ⟨A,_⟩ := (Sentence.raw_of_truth model).raw
  let tr := M.sound
  obtain ⟨a,ha⟩ := tr.pr (ParamSum.within_pr K)
  obtain ⟨e,he⟩ := tr.names _ (re K)
  have ti := M.small _ (presented_ranked _ (sum_type K).le)
  intro σ τ _
  apply (Formula.real_all _ _).mpr
  intro r
  apply (instance_real _).mpr
  rw [update_self]
  obtain ⟨L,l,hl⟩ := graph A M.P a r
  obtain ⟨E,v,eq⟩ := graph A M.P e r
  have t := slice_truth tr (spec K a e) A Sentence.body Sentence.pure (standard_full K ha he) r
  rw [slice_eq A K r hl eq] at t
  have laws := ((Param.reading A K r L E).real_body _).mp t
  exact ⟨L,l,E,v,((Param.reading A K r L E).real_body _).mpr laws,
    hl.symm ▸ restrict tr A ha (standard_order (Fair.Sum.presentation K)) ti r⟩

theorem full_exact (K : ℕ) :
    woPTO aca₀ {allBands K} = epsilonAbove (b (K+1)) ∧
    woPTO strongBase {allBands K} = epsilonAbove (b (K+1)) := by
  obtain ⟨Q,r,ns,p,h⟩ := reaches K
  refine Power.exact_types ⟨Q,r,ns,?_,h⟩ (full_upper K)
  apply complete
  intro N _ W D non base hyp
  have model : ModelOf numberTruth W D := ⟨non,base⟩
  obtain ⟨A,_⟩ := (Sentence.raw_of_truth model).raw
  exact sound p base (by
    rintro φ e
    rw [Set.mem_singleton_iff.mp e]
    exact weaker A (hyp _ rfl))

theorem quantifier (K : ℕ) :
    woPTO aca₀ {allBands K} = epsilonAbove (woPTO aca₀ (theoryAt K)) := by
  rw [(full_exact K).1,(Fair.Sum.pto K).1,sum_type]

theorem quantifier_strict (K : ℕ) :
    woPTO aca₀ (theoryAt K) < woPTO aca₀ {allBands K} := by
  rw [quantifier]
  exact epsilonAbove_lt _

#print axioms at_numeral
#print axioms full_exact
#print axioms quantifier
#print axioms quantifier_strict
end OmegaY.PTO.Gap.Dynamic
