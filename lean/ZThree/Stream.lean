import ZThree.Columns

/-!
Internal recursion along the entire numerical sort. Each finite
prefix is represented by a single real, and extension changes
only one column. The domain need not have any external order type.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open OneY.PairPTO.ACA
open Ground
variable {M : Model} {X : Type} {Γ : Ctx M X} {i : M.N} {x q : M.R}

structure Flow (M : Model) where
  dom : M.R → Prop
  step : M.R → M.R → Prop
  visible : Unary (M:=M) dom
  reads : Binary (M:=M) step
  total : ∀ x, dom x → ∃ y, dom y ∧ step x y
  unique : ∀ x y z, dom x → dom y → dom z → step x y → step x z → y=z

namespace Flow
variable (V : Flow M) (B : Ground M)

def Prefix (x q : M.R) (m : M.N) :=
  B.col q B.zero = x ∧
  (∀ i, le (M:=M) i m → V.dom (B.col q i)) ∧
    ∀ i, M.pred lessIndex i m → V.step (B.col q i) (B.col q (B.succ i))

theorem prefix_def {a b : X → M.R} {m : X → M.N} (s : Real Γ a)
    (t : Real Γ b) (w : Num Γ m) :
    Simple Γ (fun z => V.Prefix B (a z) (b z) (m z)) := by
  unfold Prefix
  refine ((B.col_def t (Num.const _)).eq s).and (Simple.and (allN ?_) (allN ?_))
  · intro Y Δ π k j h
    exact (le_def (num h) (w.comp k)).imp ((B.col_def (t.comp k) (num h)).unary V.visible)
  intro Y Δ π k j h
  exact ((num h).lt (w.comp k)).imp
    ((B.col_def (t.comp k) (num h)).binary (B.col_def (t.comp k) ((num h).next B)) V.reads)

theorem exists_prefix (h : V.dom x) (m : M.N) : ∃ q, V.Prefix B x q m := by
  let P := fun i => ∃ q, V.Prefix B x q i
  have d : Simple (numCtx M) P := by
    refine exR ?_
    intro X Γ π r q t
    exact V.prefix_def B (Real.const _) (real t) (num (r.num (numId _)))
  refine B.induction d ?_ ?_ m
  · obtain ⟨q,v,_⟩ := B.change x B.zero x
    refine ⟨q,v,?_,fun _ l => (B.ar.zero _ l).elim⟩
    rintro i (rfl|l)
    · rwa [v]
    exact (B.ar.zero _ l).elim
  rintro i ⟨q,s,a,e⟩
  obtain ⟨y,t,p⟩ := V.total _ (a i (.inl rfl))
  obtain ⟨u,g,w⟩ := B.change q (B.succ i) y
  have before {j} (l : le (M:=M) j i) : B.col u j = B.col q j := by
    apply w
    intro e
    have a : M.pred lessIndex i j := e.symm ▸ B.ar.lt_succ i
    rcases l with rfl|l
    · exact B.ar.linear.irrefl _ a
    exact B.ar.linear.irrefl _ (B.ar.linear.trans _ _ _ l a)
  refine ⟨u,(w _ (B.ar.succ_ne _).symm).trans s,?_,?_⟩
  · intro j l
    rcases (B.le_succ).mp l with v|rfl
    · rw [before v];exact a _ v
    rwa [g]
  intro j l
  have r : le (M:=M) j i := by
    by_cases o : M.pred lessIndex j i
    · exact .inr o
    exact .inl (B.ar.linear.trichotomous _ _ o (fun z => (B.ar.succ i j).mpr z l))
  rw [before r]
  rcases r with rfl|d
  · rw [g];exact p
  rw [w _ (fun h => B.ar.linear.irrefl _ ((B.ar.succ_inj h) ▸ d))]
  exact e _ d

theorem restrict (p : V.Prefix B x q (B.succ i)) : V.Prefix B x q i :=
  ⟨p.1,fun _ l => p.2.1 _ ((B.le_succ).mpr (.inl l)),
    fun _ l => p.2.2 _ (B.ar.linear.trans _ _ _ l (B.ar.lt_succ _))⟩

theorem agree (x : M.R) (i : M.N) :
    ∀ q u, V.Prefix B x q i → V.Prefix B x u i → B.col q i = B.col u i := by
  let P := fun i => ∀ q u, V.Prefix B x q i → V.Prefix B x u i → B.col q i = B.col u i
  have d : Simple (numCtx M) P := by
    refine allR ?_
    intro X Γ π h q a
    refine allR ?_
    intro Y Δ ρ t u b
    have y := num ((h.trans t).num (numId M))
    have f := real (t.real a)
    exact (V.prefix_def B (Real.const _) f y).imp
      ((V.prefix_def B (Real.const _) (real b) y).imp
        ((B.col_def f y).eq (B.col_def (real b) y)))
  refine B.induction d (fun _ _ l k => l.1.trans k.1.symm) ?_ i
  intro j ih q u p r
  have e := ih q u (V.restrict B p) (V.restrict B r)
  refine V.unique (B.col q j) _ _ ((V.restrict B p).2.1 _ (.inl rfl))
    (p.2.1 _ (.inl rfl)) (r.2.1 _ (.inl rfl)) (p.2.2 _ (B.ar.lt_succ j)) ?_
  rw [e]
  exact r.2.2 _ (B.ar.lt_succ j)

theorem iterate (h : V.dom x) :
    ∃ s, B.col s B.zero = x ∧ (∀ i, V.dom (B.col s i)) ∧
      ∀ i, V.step (B.col s i) (B.col s (B.succ i)) := by
  let P := fun i j => ∃ q, V.Prefix B x q i ∧ M.lower j (B.col q i)
  have d : ∀ {X : Type} {Γ : Ctx M X} {i j}, Term Γ.num i → Term Γ.num j →
      Simple Γ (fun w => P (i w) (j w)) := by
    intro X Γ i j p r
    refine exR ?_
    intro Y Δ π t q l
    exact (V.prefix_def B (Real.const _) (real l) (num (t.num p))).and
      ((num (t.num r)).mem (B.col_def (real l) (num (t.num p))))
  obtain ⟨s,a⟩ := B.of_bits (P:=P) d
  have read (i : M.N) {q} (p : V.Prefix B x q i) : B.col s i = B.col q i := by
    refine M.real_ext fun j => (a i j).trans ⟨?_,fun e => ⟨_,p,e⟩⟩
    rintro ⟨u,t,f⟩
    exact (V.agree B _ _ _ _ t p) ▸ f
  obtain ⟨z,u⟩ := V.exists_prefix B h B.zero
  refine ⟨s,(read _ u).trans u.1,?_,?_⟩
  · intro i
    obtain ⟨_,p⟩ := V.exists_prefix B h i
    rw [read _ p]
    exact p.2.1 _ (.inl rfl)
  intro i
  obtain ⟨_,p⟩ := V.exists_prefix B h (B.succ i)
  rw [read _ p,read _ (V.restrict B p)]
  exact p.2.2 _ (B.ar.lt_succ _)

#print axioms iterate
end Flow
end GapStudy.ThreeSort.Local
