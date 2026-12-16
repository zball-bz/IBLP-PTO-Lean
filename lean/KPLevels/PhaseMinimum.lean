/- Adapted from OneYTruth/Gap/HistoryLeast.lean, Phyrion1343/WO-PTO-Lean
   b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0, see
   ../LICENSE-WO-PTO-Lean. Here only KP and its natural number
   object are used. No HeadData structure is assumed. -/

import KPLevels.PhaseLogic

namespace GapStudy.Phases
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function Reduct Thin Thin.HeadClock BoundedDef
open HeadClock.NameCode (pack pair pair_inj pair_graph)
open OldInduction (old)
noncomputable section
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
attribute [local instance] indexOrder
open GapStudy.Separation
variable [Nonempty U]
def wide_Visible (H : HeadData V) (k : ℕ) (P : (Fin k → O H) → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} (v : X → Fin k → O H),
    (∀ j, Term Γ (fun x => digit H (v x j))) → FO V Γ (fun x => P (v x))

theorem wide_some_vec {X : Type} {Γ : Set (X → U)}
    {P : X → (Fin k → O H) → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), (∀ t ∈ Γ, Term Δ (t ∘ π)) →
      ∀ v : Y → Fin k → O H, (∀ j, Term Δ (fun y => digit H (v y j))) →
        FO V Δ (fun y => P (π y) (v y))) :
    FO V Γ (fun x => ∃ v, P x v) := by
  induction k generalizing X with
  | zero =>
    refine (p id (fun _ m => .inl m) (fun _ => Fin.elim0) (fun i => Fin.elim0 i)).congr ?_
    intro x
    exact ⟨fun t => ⟨_,t⟩,fun ⟨v,h⟩ => Subsingleton.elim v (Fin.elim0 : Fin 0 → O H) ▸ h⟩
  | succ k ih =>
    have q : FO V (up Γ (digit H)) (fun z => ∃ v : Fin k → O H,
        P z.1 (Fin.cons z.2 v)) := by
      refine ih ?_
      intro Y Δ π incl v ev
      refine p (Prod.fst ∘ π) (fun t h =>
        ((show Term Γ t from .inl h).fst _).comp π incl)
        (fun y => Fin.cons (π y).2 (v y)) ?_
      intro j
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact (Term.snd Γ _).comp π incl
      | succ j => simp only [Fin.cons_succ]; exact ev _
    refine (some_known q (digit_bound H)).congr ?_
    intro x
    constructor
    · rintro ⟨u,v,h⟩
      exact ⟨_,h⟩
    rintro ⟨v,t⟩
    exact ⟨v 0,Fin.tail v,by simpa only [Fin.cons_self_tail] using t⟩

variable (M : KP V)
include M
theorem wide_least_vec {P : (Fin k → O H) → Prop}
    (defn : wide_Visible H k P) (non : ∃ v, P v) :
    ∃ v, P v ∧ ∀ u, (toLex u : Lex (Fin k → O H)) < toLex v → ¬P u := by
  induction k with
  | zero =>
    obtain ⟨v,h⟩ := non
    exact ⟨v,h,fun _ ⟨j,_⟩ => Fin.elim0 j⟩
  | succ k ih =>
    let Q (u : O H) (v : Fin k → O H) := P (Fin.cons u v)
    have pred : FO V {digit H} (fun x => ∃ v, Q x v) := by
      refine wide_some_vec ?_
      intro Y Δ π incl v ev
      refine defn (fun y => Fin.cons (π y) (v y)) ?_
      intro j
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact incl _ (Set.mem_singleton _)
      | succ j => simp only [Fin.cons_succ]; exact ev _
    obtain ⟨v,h⟩ := non
    have t : ∃ u w, Q u w := ⟨v 0,Fin.tail v,by simpa only [Q,Fin.cons_self_tail] using h⟩
    obtain ⟨a,m,l⟩ := choose_minimal M (digit_bound H) pred t
    have tail : wide_Visible H k (Q a) := by
      intro X Γ u e
      refine defn (fun x => Fin.cons a (u x)) ?_
      intro j
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact Term.const _
      | succ j => simp only [Fin.cons_succ]; exact e _
    obtain ⟨b,r,s⟩ := ih tail m
    refine ⟨_,r,?_⟩
    rintro u ⟨i,eq,lt⟩ d
    have t : Q (u 0) (Fin.tail u) := by simpa only [Q,Fin.cons_self_tail] using d
    cases i using Fin.cases with
    | zero =>
      simp only [Pi.toLex_apply,Fin.cons_zero] at lt
      exact l _ lt ⟨_,t⟩
    | succ i =>
      have first : u 0 = a := by simpa only [Pi.toLex_apply,Fin.cons_zero] using eq 0 (Fin.succ_pos i)
      rw [first] at t
      apply s _ _ t
      refine ⟨i,fun j m => ?_,?_⟩
      · simpa only [Pi.toLex_apply,Fin.cons_succ,Fin.tail] using eq j.succ (Fin.succ_lt_succ_iff.mpr m)
      simpa only [Pi.toLex_apply,Fin.cons_succ,Fin.tail] using lt

def wide_Readable (H : HeadData V) (k : ℕ) (P : Index H k → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} (i : X → Index H k),
    Term Γ (fun x => (ofLex (i x)).1.val) →
    (∀ j, Term Γ (fun x => digit H (ofLex (ofLex (i x)).2 j))) →
      FO V Γ (fun x => P (i x))

theorem wide_least_address {P : Index H k → Prop} (defn : wide_Readable H k P) (non : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, j < i → ¬P j := by
  let Q (n : Num V) (v : Fin (k+1) → O H) := P (toLex (n,toLex v))
  have pred : FO V {fun n : Num V => n.val} (fun x => ∃ v, Q x v) := by
    refine wide_some_vec ?_
    intro Y Δ π incl v ev
    exact defn (fun y => toLex (π y,toLex (v y))) (incl _ (Set.mem_singleton _)) ev
  obtain ⟨i,h⟩ := non
  obtain ⟨a,p,l⟩ := choose_minimal M (BoundedDef.numbers H) pred
    ⟨(ofLex i).1,ofLex (ofLex i).2,h⟩
  have q : wide_Visible H _ (Q a) := by
    intro X Γ v e
    exact defn (fun x => toLex (a,toLex (v x))) (Term.const a.val) e
  obtain ⟨v,e,m⟩ := wide_least_vec M q p
  refine ⟨toLex (a,toLex v),e,?_⟩
  intro j lt h
  letI := Canonical.numOrder H
  rcases Prod.Lex.lt_iff.mp lt with b | ⟨u,b⟩
  · exact l _ b ⟨ofLex (ofLex j).2,h⟩
  have t : Q (ofLex j).1 (ofLex (ofLex j).2) := h
  rw [show (ofLex j).1 = a from u] at t
  exact m _ b t

def Higher (H : HeadData V) (P : Phase H k → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} (i : X → Phase H k), TermPhase H Γ i →
    FO V Γ (fun x => P (i x))

theorem least_high {P : Phase H k → Prop}
    (d : Higher H P) (h : ∃ i, P i) :
    letI := Canonical.numOrder H
    ∃ i, P i ∧ ∀ j, j < i → ¬P j := by
  letI := Canonical.numOrder H
  let Q := fun i m n => P (toLex (i,toLex (m,n)))
  have f : wide_Readable H k (fun i => ∃ m n, Q i m n) := by
    intro X Γ i e u
    have g : FO V (up (up Γ BoundedDef.nat) BoundedDef.nat)
        (fun z => Q (i z.1.1) z.1.2 z.2) :=
      d _ ⟨(e.fst _).fst _,fun j => ((u j).fst _).fst _,
        (Term.snd _ _).fst _,.snd _ _⟩
    exact some_known (some_known g (BoundedDef.numbers H)) (BoundedDef.numbers H)
  obtain ⟨p,v⟩ := h
  obtain ⟨i,t,m⟩ := wide_least_address M (P:=fun i => ∃ m n, Q i m n) f
    ⟨(ofLex p).1,(ofLex (ofLex p).2).1,(ofLex (ofLex p).2).2,v⟩
  have l : FO V {fun x : Reduct.Num V => x.val} (fun u => ∃ v, Q i u v) := by
    have z : FO V (up {fun x : Reduct.Num V => x.val} BoundedDef.nat)
        (fun y => Q i y.1 y.2) :=
      d _ ⟨Term.const (ofLex i).1.val,fun j => Term.const (digit H (ofLex (ofLex i).2 j)),(show Term {BoundedDef.nat (V:=V)}
        BoundedDef.nat from .inl rfl).fst _,.snd _ _⟩
    exact some_known z (BoundedDef.numbers H)
  obtain ⟨a,g,r⟩ := choose_minimal M (BoundedDef.numbers H) l t
  have w : FO V {fun x : Reduct.Num V => x.val} (Q i a) :=
    d _ ⟨Term.const (ofLex i).1.val,fun j => Term.const (digit H (ofLex (ofLex i).2 j)),Term.const a.val,.inl rfl⟩
  obtain ⟨b,s,n⟩ := choose_minimal M (BoundedDef.numbers H) w g
  refine ⟨_,s,?_⟩
  rintro j p v
  rcases Prod.Lex.lt_iff.mp p with e|⟨e,t⟩
  · exact m _ e ⟨(ofLex (ofLex j).2).1,(ofLex (ofLex j).2).2,v⟩
  have t0 : Q (ofLex j).1 (ofLex (ofLex j).2).1 (ofLex (ofLex j).2).2 := v
  rw [show (ofLex j).1=i from e] at t0
  rcases Prod.Lex.lt_iff.mp t with h|⟨h,k⟩
  · exact r _ h ⟨_,t0⟩
  rw [show (ofLex (ofLex j).2).1=a from h] at t0
  exact n _ k t0

#print axioms least_high
end
end GapStudy.Phases
