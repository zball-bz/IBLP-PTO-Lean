import GapBridge.UniformAtoms

/-! Restrict the fair order sum to one variable block. Transfer the
arithmetical laws of that block through a single pair of program indices. -/
namespace OmegaY.PTO.Gap.Dynamic
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second Raw Transfer Function
open GOneCalc (slice slice_truth)
variable {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {P : N → Prop} {K a e J : ℕ}

theorem projections (A : Raw W) : DefFn W P A.left ∧ DefFn W P A.right := by
  have l := Definable₂.rel W P fstIndex
  have r := Definable₂.rel W P sndIndex
  rw [show W fstIndex = fun x y => A.left x = y from
    funext fun x => funext fun y => propext ((A.fst_graph x y).trans eq_comm)] at l
  rw [show W sndIndex = fun x y => A.right x = y from
    funext fun x => funext fun y => propext ((A.snd_graph x y).trans eq_comm)] at r
  exact ⟨l,r⟩

theorem graph (A : Raw W) (P : N → Prop) (i : ℕ) (r : N) :
    ∃ L, Definable W P L ∧ Sentence.decode W L = (fun x y => W i (A.pair r x) y) := by
  obtain ⟨l,h⟩ := projections (P:=P) A
  refine ⟨_,(Definable₂.rel W P i).pre
    ((GOneSum.pair_def A).comp (DefFn.const _ _ r) l) h,?_⟩
  funext x y
  apply propext
  rw [Sentence.decode_eq A,A.left_pair,A.right_pair]

def includeBlock (J a : ℕ) : Fml :=
  arr (.and (.rel fstIndex 0 2) (.and (.rel fstIndex 1 2) (.and
    (.rel sndIndex 1 3) (.rel a 0 3)))) (.rel J 0 1)

omit [Nonempty N] in
theorem include_block (tr : Transfer standard W P) (A : Raw W)
    (ha : standard a = ParamSum.within K) (hJ : standard J = Fair.sequence K)
    (r x y : N) (f : W a (A.pair r x) y) : W J (A.pair r x) (A.pair r y) := by
  have t (ρ : ℕ → ℕ) : (includeBlock J a).Real standard (fun _ => False) ρ := by
    simp only [includeBlock,real_arr,Fml.Real,standardModel.fst_graph,standardModel.snd_graph,
      ha,hJ,show standardModel.left = (fun x => x.unpair.1) from rfl,
      show standardModel.right = (fun x => x.unpair.2) from rfl]
    rintro ⟨b,c,d,e⟩
    exact .inr ⟨b.symm.trans c,d ▸ e⟩
  let ρ := fun i : ℕ => if i=0 then A.pair r x else if i=1 then A.pair r y else if i=2 then r else y
  have h := tr.truth _ (by simp [includeBlock,arr,Fml.Pure]) t ρ
  exact (real_arr _ _ _).mp h ⟨(A.fst_graph _ _).mpr (A.left_pair _ _).symm,
    (A.fst_graph _ _).mpr (A.left_pair _ _).symm,(A.snd_graph _ _).mpr (A.right_pair _ _).symm,f⟩

theorem restrict (tr : Transfer standard W P) (A : Raw W)
    (ha : standard a = ParamSum.within K) (hJ : standard J = Fair.sequence K)
    (ti : Induct (Definable W P) (W J)) (r : N) :
    Induct (Definable W P) (fun x y => W a (A.pair r x) y) := by
  intro Q q step x
  obtain ⟨l,h⟩ := projections (P:=P) A
  have u : Definable W P (fun z => ¬ (A.left z = r ∧ ¬ Q (A.right z))) :=
    (((DefFn.id W P).pre l (DefFn.const _ _ r)).and (q.subst h).neg).neg
  have w := ti _ u (by
    rintro t prev ⟨eq,no⟩
    apply no
    apply step
    intro z d
    have f := include_block tr A ha hJ _ _ _ d
    rw [← eq,A.pair_unpair] at f
    by_contra k
    exact prev _ f ⟨(A.left_pair _ _).trans eq,by rw [A.right_pair];exact k⟩) (A.pair r x)
  by_contra bad
  exact w ⟨A.left_pair _ _,by rw [A.right_pair];exact bad⟩

omit [Nonempty N] in
theorem change_pred {V : ℕ → N → N → Prop} {p : Fml} (h : p.Pure)
    (R S : N → Prop) (ρ : ℕ → N) : p.Real V R ρ ↔ p.Real V S ρ := by
  induction p generalizing ρ with
  | eq | rel => rfl
  | pred => contradiction
  | neg _ ih => exact not_congr (ih h _)
  | and _ _ ih jh => exact and_congr (ih h.1 _) (jh h.2 _)
  | ex _ _ ih => exact exists_congr fun _ => ih h _

theorem realized (tr : Transfer standard W P) (A : Raw W)
    (hJ : standard J = Fair.sequence K) (ti : Induct (Definable W P) (W J)) :
    Valid W (Definable W P) (Param.statement K) := by
  obtain ⟨a,ha⟩ := tr.pr (ParamSum.within_pr K)
  obtain ⟨e,he⟩ := tr.names _ (re K)
  intro ρ η _
  apply (Param.real_statement A K).mpr
  intro r
  obtain ⟨L,l,hl⟩ := graph A P a r
  obtain ⟨E,v,eq⟩ := graph A P e r
  have t := slice_truth tr (spec K a e) A Param.clauses clauses_pure (standard_clauses K ha he) r
  rw [slice_eq A K r hl eq] at t
  refine ⟨L,l,E,v,?_,hl.symm ▸ restrict tr A ha hJ ti r⟩
  apply (Param.read_clauses (Param.reading A K r L E) (fun _ => r)).mp
  exact (change_pred clauses_pure P _ _).mp t

#print axioms restrict
#print axioms realized
end OmegaY.PTO.Gap.Dynamic
