import ZThree.Stream

/-! The no-descent test is low, even though the minimum condition
quantifies over arbitrary families. The auxiliary order need only
well-order the fixed domain in this very Henkin structure. -/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {X : Type} {Γ : Ctx M X}
    {P : M.R → Prop} {R E : M.R → M.R → Prop}

def Stream (B : Ground M) (P : M.R → Prop) (E : M.R → M.R → Prop) (q : M.R) :=
  (∀ i, P (B.col q i)) ∧ ∀ i, E (B.col q (B.succ i)) (B.col q i)

theorem InternalWF.no_stream (w : InternalWF M P E) (B : Ground M) (q : M.R) :
    ¬ Stream B P E q := by
  intro h
  have d : Simple (realCtx M) (fun x => ∃ i, B.col q i = x) := by
    refine exN ?_
    intro X Γ π m i t
    exact (B.col_def (Real.const q) (num t)).graph _ (Map.refl _) (m.real (realId M))
  obtain ⟨F,g⟩ := d.realizeR B.low
  obtain ⟨x,_,l,a⟩ := w F ⟨_,h.1 B.zero,(g _).mpr ⟨_,rfl⟩⟩
  obtain ⟨i,rfl⟩ := (g _).mp l
  exact a _ (h.1 _) (h.2 i) ((g _).mpr ⟨_,rfl⟩)

structure Selection (M : Model) (P : M.R → Prop) (R : M.R → M.R → Prop) : Prop where
  wf : InternalWF M P R
  total : ∀ {x y}, P x → P y → R x y ∨ x = y ∨ R y x
  test : Binary (M:=M) R

theorem Ground.selection (B : Ground M) : Selection M B.C B.earlier :=
  ⟨B.canonical_wf,B.total,B.ord_def⟩

variable (B : Ground M)

theorem stream_of_failure {U : M.R → Prop} {F : M.F}
    (s : Selection M U R) (p : Unary (M:=M) P) (e : Binary (M:=M) E)
    (sub : ∀ x, P x → U x)
    (ne : ∃ x, P x ∧ M.upper x F)
    (no : ¬∃ x, P x ∧ M.upper x F ∧ ∀ y, P y → E y x → ¬ M.upper y F) :
    ∃ q, Stream B P E q := by
  let D := fun x => P x ∧ M.upper x F
  let L := fun x y => D y ∧ E y x
  let step := fun x y => L x y ∧ ∀ z, L x z → ¬R z y
  have dom : Unary (M:=M) D := fun u => (p u).and (Simple.elem u (Term.const F))
  have rel : Binary (M:=M) L := fun a b => (dom b).and (e b a)
  have vis : Binary (M:=M) step := by
    intro X Γ x y a b
    refine (rel a b).and (allR ?_)
    intro Y Δ π m z t
    exact (rel (m.real a) t).imp (s.test t (m.real b)).neg
  have get (x) (h : D x) : ∃ y, D y ∧ step x y := by
    have a : ∃ y, L x y := by
      by_contra b
      exact no ⟨_,h.1,h.2,fun y v i t => b ⟨y,⟨v,t⟩,i⟩⟩
    obtain ⟨Y,k⟩ := unary_family B.low (P:=L x) (fun h => rel (Term.const x) h)
    obtain ⟨z,b⟩ := a
    obtain ⟨y,_,t,r⟩ := s.wf Y ⟨z,sub _ b.1.1,(k _).mpr b⟩
    have u := (k _).mp t
    exact ⟨y,u.1,u,fun z a l => r z (sub _ a.1.1) l ((k z).mpr a)⟩
  have unique (x y z) (_ : D x) (hy : D y) (hz : D z) (a : step x y) (b : step x z) :
      y=z := by
    rcases s.total (sub _ hy.1) (sub _ hz.1) with m|m|m
    · exact (b.2 _ a.1 m).elim
    · exact m
    exact (a.2 _ b.1 m).elim
  let V : Flow M := ⟨D,step,dom,vis,get,unique⟩
  obtain ⟨x,h⟩ := ne
  obtain ⟨q,_,m,t⟩ := V.iterate B (x:=x) h
  exact ⟨q,fun i => (m i).1,fun i => (t i).1.2⟩

theorem no_stream_iff {U : M.R → Prop} (s : Selection M U R)
    (p : Unary (M:=M) P) (e : Binary (M:=M) E) (sub : ∀ x, P x → U x) :
    (∀ q, ¬ Stream B P E q) ↔ InternalWF M P E := by
  constructor
  · intro h F d
    by_contra b
    obtain ⟨q,t⟩ := stream_of_failure B s p e sub (F:=F) d b
    exact h q t
  exact fun w => w.no_stream B

theorem canonical_criterion (p : Unary (M:=M) P) (e : Binary (M:=M) E)
    (sub : ∀ x, P x → B.C x) :
    (∀ q, ¬ Stream B P E q) ↔ InternalWF M P E :=
  no_stream_iff B B.selection p e sub

#print axioms no_stream_iff
#print axioms canonical_criterion
end GapStudy.ThreeSort.Local
