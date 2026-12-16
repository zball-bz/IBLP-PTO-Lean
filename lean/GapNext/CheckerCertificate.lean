import GapNext.CheckerBits

/-! A certificate gives numerical bounds for the tested rows and addresses. Exhaustion below the finite bit-table bound entails failure for every possible row of answers. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


namespace Gate
variable (g : Gate)

theorem fits_pr {X : Type} [Primcodable X] {a v c : X → ℕ}
    (p : Primrec a) (q : Primrec v) (t : Primrec c) :
    PrimrecPred (fun x => g.fits Raw.standardModel (a x) (v x) (c x)) := by
  induction g with
  | atom y =>
    exact (Primrec.nat_lt.comp (y.pr p q) t).of_eq fun _ => by rw [fits,standard_less]
  | neg _ h => exact h
  | and _ _ h k => exact h.and k
  | ok => exact (Primrec.eq.comp p p).of_eq fun _ => by simp [fits]

theorem eval_pr {X : Type} [Primcodable X] {a v c : X → ℕ}
    (p : Primrec a) (q : Primrec v) (t : Primrec c) :
    PrimrecPred (fun x => g.eval Raw.standardModel (a x) (v x) (bits Raw.standardModel (c x))) := by
  induction g with
  | atom y => exact bits_pr.comp t (y.pr p q)
  | neg _ h => exact h.not
  | and _ _ h k => exact h.and k
  | ok => exact (Primrec.eq.comp p p).of_eq fun _ => by simp [eval]

def fails (e n m : ℕ) : Prop :=
  (∀ r, r<n → g.fits Raw.standardModel e r m) ∧
  ∀ b, b<cap m → ∃ r, r<n ∧ ¬g.eval Raw.standardModel e r (bits Raw.standardModel b)

theorem forall_pr {X : Type} [Primcodable X] {b : X → ℕ} {P : X → ℕ → Prop}
    (h : Primrec b) (p : PrimrecPred (fun z : ℕ × X => P z.2 z.1)) :
    PrimrecPred fun x => ∀ i, i<b x → P x i := by
  have v : PrimrecRel (fun i x => P x i) := p
  exact (v.forall_mem_list.comp (Primrec.list_range.comp h) Primrec.id).of_eq fun x => by simp

theorem exists_pr {X : Type} [Primcodable X] {b : X → ℕ} {P : X → ℕ → Prop}
    (h : Primrec b) (p : PrimrecPred (fun z : ℕ × X => P z.2 z.1)) :
    PrimrecPred fun x => ∃ i, i<b x ∧ P x i := by
  have v : PrimrecRel (fun i x => P x i) := p
  exact (v.exists_mem_list.comp (Primrec.list_range.comp h) Primrec.id).of_eq fun x => by simp

theorem fails_pr {X : Type} [Primcodable X] {a v c : X → ℕ}
    (p : Primrec a) (q : Primrec v) (t : Primrec c) :
    PrimrecPred (fun x => g.fails (a x) (v x) (c x)) := by
  unfold fails
  apply PrimrecPred.and
  · exact forall_pr q (g.fits_pr (p.comp Primrec.snd) Primrec.fst (t.comp Primrec.snd))
  apply forall_pr (cap_pr.comp t)
  apply exists_pr (q.comp Primrec.snd)
  exact (g.eval_pr (p.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst
    (Primrec.fst.comp Primrec.snd)).not

def denied (e : ℕ) := ∃ n m, g.fails e n m

theorem denied_re : REPred g.denied := by
  let P := fun e z : ℕ => g.fails e z.unpair.1 z.unpair.2
  have p : PrimrecRel P := g.fails_pr Primrec.fst
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  open Classical in
    have f : Partrec (fun z => Nat.rfind fun k => Part.some (decide (P z k))) :=
      Partrec.rfind (show PrimrecPred (fun z : ℕ × ℕ => P z.1 z.2) from p).computablePred.decide.partrec
    refine f.dom_re.of_eq fun z => ?_
    constructor
    · intro h
      obtain ⟨k,t,_⟩ := Nat.rfind_dom.mp h
      exact ⟨_,_,of_decide_eq_true (Part.mem_some_iff.mp t).symm⟩
    rintro ⟨n,m,h⟩
    have r : P z (Nat.pair n m) := by simpa only [P,Nat.unpair_pair] using h
    exact Nat.rfind_dom.mpr ⟨_,Part.mem_some_iff.mpr (decide_eq_true r).symm,fun _ => trivial⟩

def Reject (R : Raw W) (e : N) := ∃ n m,
  (∀ r, W lessIndex r n → g.fits R e r m) ∧
  ∀ b, ∃ r, W lessIndex r n ∧ ¬g.eval R e r (bits R b)

theorem rejects {e : ℕ} (h : g.denied e) : g.Reject Raw.standardModel e := by
  obtain ⟨n,m,p,q⟩ := h
  refine ⟨n,m,by rw [standard_less];exact p,?_⟩
  intro b
  obtain ⟨i,v,w⟩ := pack (bits Raw.standardModel b) m
  obtain ⟨r,l,t⟩ := q i v
  exact ⟨r,by rwa [standard_less],mt (agree (p _ l) (by rw [standard_less];exact w)).mpr t⟩

#print axioms denied_re
end Gate
end GapStudy.GapNext.Ceiling.Checker
