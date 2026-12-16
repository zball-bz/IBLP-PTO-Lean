import IBLPHistory.Induct

/-! A full-domain search-free program from the upstream calculus is a
literal primitive presentation for our three-sorted theory.  We prove
the relation primitive recursive and use a domain test proved total on
all inputs of every arithmetic model, keeping the comparator index. -/
namespace GapStudy.History
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap ThreeSort ThreeSort.Arithmetic ThreeSort.Arithmetic.Primitive
open Nat.Partrec (Code)
open scoped Classical

theorem eval_pr (c : Code) (h : NoSearch c) :
    ∃ f : ℕ → ℕ, Nat.Primrec f ∧ ∀ x, c.eval x = Part.some (f x) := by
  induction c with
  | zero => exact ⟨_,.zero,fun _ => rfl⟩
  | succ => exact ⟨_,.succ,fun _ => rfl⟩
  | left => exact ⟨_,.left,fun _ => rfl⟩
  | right => exact ⟨_,.right,fun _ => rfl⟩
  | pair c d a b =>
    obtain ⟨f,q,e⟩ := a h.1
    obtain ⟨g,r,l⟩ := b h.2
    refine ⟨_,q.pair r,fun x => ?_⟩
    simp only [Code.eval,e,l,Seq.seq]
    change (Part.map Nat.pair (Part.some (f x))).bind
      (fun y => Part.map y (Part.some (g x))) = _
    rw [Part.map_some,Part.bind_some,Part.map_some]
  | comp c d a b =>
    obtain ⟨f,q,e⟩ := a h.1
    obtain ⟨g,r,l⟩ := b h.2
    refine ⟨_,q.comp r,fun x => ?_⟩
    change (d.eval x).bind (fun y => c.eval y) = _
    rw [l,Part.bind_some,e]
  | prec c d a b =>
    obtain ⟨f,q,e⟩ := a h.1
    obtain ⟨g,r,l⟩ := b h.2
    refine ⟨_,q.prec r,fun x => ?_⟩
    obtain ⟨z,n,rfl⟩ : ∃ z n, Nat.pair z n = x := ⟨_,_,Nat.pair_unpair x⟩
    rw [Nat.unpaired,Nat.unpair_pair]
    induction n with
    | zero => rw [Code.eval_prec_zero]; exact e _
    | succ n ih =>
      rw [Code.eval_prec_succ,ih,Part.bind_eq_bind,Part.bind_some,l]
  | rfind' => exact False.elim h

theorem actual_pr (Q : Presentation) (h : NoSearch Q.index) : PrimrecRel Q.lt := by
  obtain ⟨f,p,b⟩ := eval_pr _ h
  have t : Primrec (fun z : ℕ × ℕ => f (Nat.pair z.1 z.2)) :=
    (Primrec.nat_iff.mpr p).comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd)
  apply (Primrec.eq.comp t (Primrec.const 1)).of_eq
  rintro ⟨x,y⟩
  have e := Part.some_inj.mp ((b (Nat.pair x y)).symm.trans (Q.computes x y))
  change f (Nat.pair x y)=1 ↔ Q.lt x y
  rw [e]
  by_cases r : Q.lt x y <;> simp [r]

def universal : Code := .const 1
theorem universal_decision : Decision universal (fun _ _ => True) :=
  ⟨NoSearch.const _,fun x y => by simp [universal]⟩

theorem universal_works {N : Type} {W : ℕ → N → N → Prop} (A : Raw W) (x : N) :
    Descent.inside W (some (indexOf universal)) x := by
  change W (indexOf universal) x x
  apply (A.test _ _ _).mpr
  exact (A.comp_eq _ _ _ _).mpr ⟨_,(A.zero_eq _ _).mpr rfl,(A.succ_eq _ _).mpr rfl⟩

noncomputable def present (Q : Presentation) (h : NoSearch Q.index) : Presented where
  domain _ := True
  relation := Q.lt
  domain_pr := (Primrec.eq.comp Primrec.id Primrec.id).of_eq (fun _ => iff_true_intro rfl)
  relation_pr := actual_pr Q h
  domain_code := universal
  relation_code := Q.index
  domain_test := universal_decision
  relation_test := ⟨h,Q.computes⟩
  well := by
    letI := Q.wo
    change IsWellOrder _ (Subrel Q.lt (fun _ => True))
    infer_instance

theorem present_type (Q : Presentation) (h : NoSearch Q.index) :
    (present Q h).otp = Q.otp := by
  letI := Q.wo
  letI := (present Q h).well
  let e : (fun x y : {x // (present Q h).domain x} =>
      (present Q h).relation x.val y.val) ≃r Q.lt :=
    ⟨⟨Subtype.val,fun x => ⟨x,trivial⟩,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  exact e.ordinalType_congr

theorem present_true {M : ThreeSort.Model} (m : Numeric M)
    (Q : Presentation) (h : NoSearch Q.index)
    (v : IsStrictTotalOrder M.N (M.pred (indexOf Q.index)))
    (t : Induct (Arithmetic.Reals M) (M.pred (indexOf Q.index))) :
    WO M (present Q h).declared := by
  letI := M.num
  obtain ⟨R,_⟩ := m.pa
  rw [WO,min_iff m]
  refine ⟨{ irrefl := fun x e => v.irrefl x.val e
            trans := fun x y z => v.trans x.val y.val z.val
            trichotomous := fun x y a b => Subtype.ext (v.trichotomous x.val y.val a b) },?_⟩
  intro P p g x _
  exact t P p (fun i b => g i (universal_works R _) (fun j _ a => b j a)) x

#print axioms eval_pr
#print axioms present_type
#print axioms present_true
end GapStudy.History
