/-
Proofs adapted from BareGap/Arithmetic and BareGap/Guard in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Generalize to an arbitrary first-order extension of the base and retain the strict improvement contributed by the empty transcript.
-/
import Carry.OpenRoot
import Carry.OpenPoint

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Ordinal
open scoped Classical
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {A : Presentation}
  {p : Formula}

theorem name_pack (M : Ground V) (s : Endpoint.OpenBand.OmegaCut M.toHeadData n) :
    ∃ K : Ground (TestExtension.extend M.toHeadData), Endpoint.OpenBand.OmegaCut K.toHeadData n ∧
      BareRun.Named K.toHeadData := by
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨K,t⟩ := (once_models (V := TestExtension.extend M.toHeadData) n).mp
    (fun p e => (TestExtension.valid (TestExtension.agrees _) (original_once e)).mp
      ((once_models n).mpr ⟨M,s⟩ p e))
  exact ⟨K,t,TestExtension.extension_named _ _⟩

/-- The added truths have no real quantifiers after relativization.
Later we retain only the finitely many used by one proof. -/
def trueOnce (n : ℕ) := once n ∪ ax '' numberTruth

theorem trueOnce_pure (h : p ∈ trueOnce n) : p.firstOrder := by
  rcases h with h|⟨p,_,rfl⟩
  · exact once_pure h
  exact ax_pure p

theorem pack_truth {Q : Declared.Order}
    (f : ∀ {U : Type} {V : ℕ → U → U → Prop} (M : Ground V), Endpoint.OpenBand.OmegaCut M.toHeadData n →
      BareRun.Named M.toHeadData → ModelOf numberTruth (Tests V) (Reals V) →
        IsStrictTotalOrder {x // Descent.inside (Tests V) Q.dom x}
          (fun x y => Tests V Q.rel x.val y.val) ∧
        Descent.OnDomain (Tests V) (Reals V) Q.dom Q.rel) :
    proves (trueOnce n) Q := by
  apply (proof_iff (fun _ h => trueOnce_pure h) _).mpr
  intro U inst V hyp
  obtain ⟨M,s⟩ := (once_models n).mp (fun _ h => hyp _ (.inl h))
  obtain ⟨K,t,g⟩ := name_pack M s
  apply (valid_wo M.toHeadData Q).mpr
  unfold Holds
  rw [← Eliminate.tests_eq]
  apply f K t g
  refine ⟨g.frame.aca.existsSet,?_⟩
  intro p e
  cases e with
  | number h =>
    rw [Eliminate.tests_eq]
    exact (valid_translation M.toHeadData p).mp (hyp _ (.inr ⟨p,h,rfl⟩))
  | induction => exact g.frame.aca.base _ .induction
  | comp a b => exact g.frame.aca.base _ (.comp a b)


variable {Γ : Set Formula}

/-- Strict improvement is available over any first-order extension of the common base. -/
theorem select_facts {Q : Declared.Order} (d : proves (Γ ∪ ax '' numberTruth) Q) :
    ∃ s : Set Formula, s.Finite ∧ s ⊆ numberTruth ∧
      proves (Γ ∪ ax '' s) Q := by
  obtain ⟨F,f,u,p⟩ := Derives.support d
  let G := F ∩ (ax '' numberTruth)
  have e : ∀ z : G, ∃ q, numberTruth q ∧ ax q = z.val := fun z => z.property.2
  choose q h using e
  letI : Finite G := f.inter_of_left _
  refine ⟨Set.range q,Set.finite_range _,?_,p.mono ?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (h z).1
  intro z hz
  rcases u hz with a|a
  · exact .inl a
  let y : G := ⟨z,hz,a⟩
  exact .inr ⟨_,⟨y,rfl⟩,(h y).2⟩

theorem larger_in (sub : ∀ p, Base p → p ∈ Γ)
    (pure : ∀ p ∈ Γ, p.firstOrder) (ns : NoSearch A.index) (d : proves (Γ ∪ ax '' numberTruth) (Declared.ofFull A)) :
    ∃ T : Presentation, NoSearch T.index ∧ proves (Γ) (Declared.ofFull T) ∧
      A.otp < T.otp := by
  obtain ⟨s,fin,u,pr⟩ := select_facts d
  obtain ⟨Q,p,⟨g,t⟩,r⟩ := Raw.finite_check Raw.certified_relation s fin Raw.PR.id
  let P : Raw.Pred := fun R x => Q R (R.pair x R.zero)
  have test : Raw.PRPred P := p.pre (Raw.PR.id.pair Raw.PR.zero)
  have facts : Raw.AllFacts s standard := fun _ h => (u h).2
  have full := Raw.compare_contains (P:=P) A ⟨g,fun x m => t x _ m facts⟩
  obtain ⟨c,hc,h⟩ := Raw.kb_pr (Raw.active_pr A ns test)
  have eq {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
      (R : RawModel W) : W (indexOf (Raw.bit c)) = Raw.compare A P R := by
    funext x y
    apply propext
    rw [R.test]
    change R.run (Raw.bit c) _ R.one ↔ _
    simp only [R.bit_iff c hc,h,R.left_pair,R.right_pair,Raw.compare]
  let S := RawModel.standardModel
  letI : IsWellOrder Nat (Geo.GuardKB.Lt (Raw.active A P S) (Raw.len S) (Raw.digit S)) :=
    Raw.standard_wellorder A ns test
  have run (x y) : (Raw.bit c).eval (Nat.pair x y) =
      Part.some (if Raw.compare A P S x y then 1 else 0) := by
    have tr := S.test (Raw.bit c) x y
    rw [eq S] at tr
    apply Part.eq_some_iff.mpr
    split
    · next e => exact tr.mp e
    · next e => exact (S.bit_output c hc (S.pair x y)).resolve_right (mt tr.mpr e)
  let T : Presentation := ⟨Raw.bit c,Raw.compare A P S,run,
    inferInstanceAs (IsWellOrder Nat (Geo.GuardKB.Lt (Raw.active A P S) (Raw.len S) (Raw.digit S)))⟩
  refine ⟨T,Raw.bit_noSearch hc,?_,Geo.GuardKB.strict_type _ _ _ _ full⟩
  apply (proof_iff pure _).mpr
  intro U inst V models
  obtain ⟨M⟩ := base_iff.mp (fun p h => models p (sub p h))
  let H := M.toHeadData
  apply (valid_wo H _).mpr
  let W := Eliminate.relation H
  let D := Reals V
  obtain ⟨K,k⟩ := named H
  letI : Nonempty (Num V) := k.frame.sorts.num
  have m : ModelOf paBase W D := by
    unfold W D
    rw [← Eliminate.tests_eq]
    exact k.frame.aca
  obtain ⟨O,order,z,succ,pred,_⟩ := m.pa
  obtain ⟨X,hx⟩ := m.existsSet
  obtain ⟨l,zero,R,_⟩ := RawModel.of_raw O order z succ pred (m.ti_with hx)
  have lin : IsStrictTotalOrder (Num V) (W (indexOf (Raw.bit c))) := by
    rw [eq R]
    exact Geo.GuardKB.internal_strict (Raw.admissible R (Raw.active_pr A ns test))
      (Raw.len_fn R) (fun f b => Raw.digit_fn R f b)
  refine ⟨{ irrefl := fun x => lin.irrefl x.val
            trans := fun x y z => lin.trans x.val y.val z.val
            trichotomous := fun x y a b => Subtype.ext (lin.trichotomous x.val y.val a b) },?_⟩
  suffices Induct D (W (indexOf (Raw.bit c))) from
    fun Y hy prog x _ => this Y hy (fun i ih => prog i trivial fun j _ h => ih j h) x
  intro Y hy prog
  obtain ⟨l',zero',B,hB⟩ := RawModel.of_raw O order z succ pred (m.ti_with hy)
  have tB : Geo.TI B.M (W (indexOf (Raw.bit c))) := by
    rw [eq B]
    apply Raw.compare_ti A ns test
    rintro ⟨f,_,path⟩
    have all : Raw.AllFacts s W := by
      apply r B f B.zero
      intro k
      obtain ⟨x,q,b,a⟩ := path k
      exact ⟨x,b,a,q⟩
    have good : ∀ p ∈ s, Valid W D p := by
      intro p mem ρ η _
      exact (p.forget_real (u mem).1 W D (fun _ => False) ρ η).mpr (all p mem ρ)
    have ind := ((valid_wo H (Declared.ofFull A)).mp
      (sound pr (fun _ mem => False.elim mem) (by
        rintro φ (a|⟨φ,mem,rfl⟩)
        · exact models φ a
        exact (valid_translation H φ).mpr (good φ mem)))).2
    intro Z hz ih x
    rw [Geo.Ad,hB] at hz
    exact ind Z (m.closed hy hz) (fun i _ prev => ih i fun j l => prev j trivial l) x trivial
  have y : Geo.Ad B.M Y := by
    rw [Geo.Ad,hB]
    exact Definable.predicate W Y
  exact tB Y y prog


theorem larger_guard (ns : NoSearch A.index) (d : proves (trueOnce n) (Declared.ofFull A)) :
    ∃ T : Presentation, NoSearch T.index ∧ proves (once n) (Declared.ofFull T) ∧
      A.otp < T.otp :=
  larger_in (Γ:=once n) (fun _ p => .inl p) (fun _ h => once_pure h) ns d

theorem above (ns : NoSearch A.index) (d : proves (trueOnce n) (Declared.ofFull A)) :
    A.otp < pto (once n) := by
  obtain ⟨T,_,pr,l⟩ := larger_guard ns d
  exact l.trans_le ((Declared.full_le T).trans (otp_le pr))

#print axioms pack_truth
#print axioms above
end OmegaY.PTO.Gap.Thin.Bare.Reglue

