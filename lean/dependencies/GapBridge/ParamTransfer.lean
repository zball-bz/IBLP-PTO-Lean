import GapBridge.ParamChart

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/OmegaPTO/FormulaFrame.lean, FormulaTarget.lean and OneYTruth/Gap/GOneCalc.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Sentence.Local
open OneY.PairPTO.ACA Geo

variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}
  {V : Nat → N → N → Prop} {D : Data V} (B : Frame M D)
include B


variable {n f p q x : N}

theorem Frame.param_fit (laws : Gap.Param.Laws D) (a : Fits M.S M.atIndex D.arity p x)
    (b : Lift M D.arity f p q) (l : x < n) (inc : Inc M (V 0) n f) :
    D.Fits q (M.atIndex f x) := by
  simp only [Data.Fits,B.num,B.get]
  intro i ik
  constructor
  · rcases B.finite a b ik with ⟨z,_⟩|⟨v,h,u,_⟩
    · exact .inl z
    · exact .inr ⟨_,u,h.eq_or_lt.imp (congrArg _) (fun lt => inc _ _ lt l)⟩
  · rintro j ji ⟨u,h,z⟩
    rcases B.finite a b ik with ⟨e,_⟩|⟨v,hv,g,ev⟩
    · rw [← e,B.z,B.s] at h
      exact nz M u h
    rw [← g,B.s] at h
    obtain rfl := inj M h
    have jk := ji.trans ik
    have no := (a i ik).2 j ji
    rcases B.finite a b jk with ⟨_,e⟩|⟨w,hw,t,ew⟩
    · exact no ⟨_,ev,.inl e⟩
    rcases z with e|⟨d,e,lt⟩
    · rw [← t,B.z,B.s] at e
      exact nz M _ e.symm
    rw [← t,B.s] at e
    obtain rfl := inj M e
    rcases lt_trichotomy v w with vw|rfl|wv
    · exact no ⟨_,ev,.inr ⟨_,ew,vw⟩⟩
    · exact laws.irrefl _ lt
    · exact laws.irrefl _ (laws.trans _ _ _ lt (inc _ _ wv (hv.trans_lt l)))

theorem Frame.param_target (laws : Gap.Param.Laws D) : Target M D.arity D.layers (V 0) D.R := by
  refine ⟨B.order_def,B.atom_def,laws.trans,?_,?_,?_⟩
  · obtain ⟨u,v,uv,t,high,start⟩ := laws.seed
    refine ⟨u,v,uv,?_⟩
    intro f l p a b h fit q lift
    have inc : Inc M (V 0) (M.S 0) f := by
      intro x y xy yl
      exact ((M.zero x).not_gt (xy.trans_le (M.lt_next_iff.mp yl))).elim
    apply laws.weaken _ _ t _ _ (B.param_fit laws fit lift (M.lt_next _) inc) (B.high fit lift high)
    rw [a,b]
    exact start l (B.num.symm ▸ h)
  · intro n f l p v x y inc xn fp fv less w q lift
    obtain ⟨s,ls⟩ := lift_exists M D.arity f v
    apply laws.weaken _ _ s _ _ (B.param_fit laws fp lift xn inc) _ (w s ls)
    rcases less with e|e
    · exact .inl (B.earlier fv xn inc lift ls e)
    · right
      simp only [Data.Equal,B.num,B.get]
      exact fun i ik => lift.eq ls ik ik (e i ik)
  · intro n c k θ f cn inc fit pay
    obtain ⟨t,lt⟩ := lift_exists M D.arity f θ
    have ax := laws.reflect n c k t (M.atIndex f n) f (M.atIndex f c)
    simp only [PairClause.Reading.Inc,PairClause.Reading.Low,Data.Inside,Data.Endpoint,
      B.num,B.get] at ax
    obtain ⟨g,gs,fix,low,inner,top⟩ := ax cn trivial
      (fun i j ij jn => inc i j ij (jn.trans (M.lt_next _)))
      (fun i h => inc i n h (M.lt_next _)) (pay t lt)
    refine ⟨g,gs,fix,low,?_,?_⟩
    · intro l p x y fp xy yn edge q lift
      obtain ⟨w,lw⟩ := lift_exists M D.arity f p
      exact inner l w q x y (xy.trans yn) yn (B.move fp (xy.trans yn) lw lift) (edge w lw)
    · intro l p x fp xn early edge q lift
      obtain ⟨w,lw⟩ := lift_exists M D.arity f p
      exact top l w q x xn (B.move fp xn lw lift)
        (early.imp_right fun h => ⟨h.1,B.earlier fit (cn.trans (M.lt_next _)) inc lw lt h.2⟩)
        (edge w lw)

theorem Frame.param_induction {A : Plan N} {J : N → N → Prop} (laws : Gap.Param.Laws D)
    (internal : A.Internal M) (v : Valid A M.S M.atIndex D.arity D.layers J)
    (ti : TI M (V 0)) : TI M J :=
  pullback (B.param_target laws) internal v ti

end OmegaY.PTO.Sentence.Local

namespace OmegaY.PTO.Gap.Param
open OneY.PairPTO OneY.PairPTO.ACA PairClause Transfer PlanLanguage Geo Raw Function
open OmegaY.PTO.Gap.GOneCalc (slice slice_truth slot4 slot5 pair_unique)
open OmegaY.PTO.Sentence (num)
variable {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

def Plans (W : ℕ → N → N → Prop) (K i : ℕ) :=
  ∀ (P : N → Prop), Transfer standard W P → ∀ [_o : LinearOrder N] [_z : Zero N]
    (R : RawModel W) (r : N), ∃ B : Plan N, B.Internal R.M ∧
    Sentence.Local.Valid B R.M.S R.M.atIndex (num R.toRaw K) (R.S r)
      (fun x y => W i (R.pair r x) y)

theorem plans (K L : ℕ) (code : ∀ r x y, standard L (Nat.pair r x) y ↔
    Fair.Lt K r x y) : Plans W K L := by
  intro P h o z R r
  obtain ⟨a,wa,w,w',_⟩ := h.unary (width_pr K)
  obtain ⟨b,po,p,p',_⟩ := h.unary (position_pr K)
  obtain ⟨e,f⟩ := h.pr (r:=stageEdge K) (edge_pr K)
  have leq : W leftIndex = fun x y => R.left x = y := by
    rw [Second.Uniform.index_eq h (i:=leftIndex) (j:=fstIndex) (by
      rw [standard_left]
      exact funext fun x => funext fun y => propext (eq_comm.trans (standardModel.fst_graph x y).symm))]
    exact funext fun x => funext fun y => propext ((R.fst_graph x y).trans eq_comm)
  have req : W rightIndex = fun x y => R.right x = y := by
    rw [Second.Uniform.index_eq h (i:=rightIndex) (j:=sndIndex) (by
      rw [standard_right]
      exact funext fun x => funext fun y => propext (eq_comm.trans (standardModel.snd_graph x y).symm))]
    exact funext fun x => funext fun y => propext ((R.snd_graph x y).trans eq_comm)
  let J := chart K e L R.toRaw r w' p' leq req
  have tr := slice_truth h (spec K a b e L) R.toRaw (Sentence.Local.Syntax.laws slots slot4 slot5)
    (Sentence.Local.Syntax.pure_laws _ _ _) (nat_valid K e L w p f code) r
  have v := (Sentence.Local.Syntax.real_laws J ((at_less K a b e L R.toRaw r).trans R.less)
    (fun _ => R.z) (K:=num R.toRaw K) (r:=R.S r) (fun _ => rfl) (fun _ => rfl)
    slot4 slot5 R.M.zero _).mp tr
  rw [show J.op 2 = R.M.S from R.s,show J.atPos = R.M.atIndex from funext fun i =>
    funext fun j => R.get _ _,at_order] at v
  refine ⟨J.plan slot4,⟨?_,?_,?_⟩,v⟩
  · unfold J
    rw [chart_plan K e L R.toRaw r w' p' leq req]
    have d : Fn R.M wa := R.M.graph (fun gu gv =>
      (R.relation a gu gv).of_eq (fun _ => by rw [w']))
    change Fn R.M (fun t => wa (R.pair r t))
    rw [R.p]
    exact d.comp (R.M.pair_fn (R.M.const r) R.M.ident)
  · unfold J
    rw [chart_plan K e L R.toRaw r w' p' leq req]
    intro i j di dj
    have d : Fn R.M po := R.M.graph (fun gu gv =>
      (R.relation b gu gv).of_eq (fun _ => by rw [p']))
    change Fn R.M (fun t => po (R.pair r (R.pair (i t) (j t))))
    rw [R.p]
    exact d.comp (R.M.pair_fn (R.M.const r) (di.pair dj))
  · unfold J
    rw [chart_plan K e L R.toRaw r w' p' leq req]
    intro i j k x y di dj dk dx dy
    change Ad R.M (fun t => slice (spec K a b e L) R.toRaw r slot4 (i t)
      (R.pair (j t) (R.pair (k t) (R.pair (x t) (y t)))))
    rw [at_edge,R.p]
    exact R.relation e (R.M.pair_fn (R.M.const r) di) (dj.pair (dk.pair (dx.pair dy)))


open Second
theorem block_induction (K : ℕ) (m : ModelOf numberTruth W D) (v : Valid W D (statement K))
    (S : Raw W) (L : ℕ)
    (code : ∀ r x y, standard L (Nat.pair r x) y ↔ Fair.Lt K r x y)
    (r : N) : Induct D (fun x y => W L (S.pair r x) y) := by
  intro A ha
  let ρ := fun _ : ℕ => r
  obtain ⟨X,l,E,e,b,w⟩ := (real_statement S K).mp (v ρ (fun _ => A) (fun _ => ha)) r
  obtain ⟨P,p,dX,dE,dA⟩ := join (m.transfer (fun _ => False)) m.base l e ha
  obtain ⟨J,ord,z,s,pred⟩ := (Sentence.raw_of_truth m).raw
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw J ord z s pred (m.ti_with p)
  have lift {Y : N → Prop} (d : Definable W P Y) : Ad R.M Y := by
    unfold Ad
    rwa [eq]
  obtain ⟨B,internal,cert⟩ := plans K L code P (m.transfer P) R r
  rw [pair_unique S R.toRaw]
  have b' : Laws (reading R.toRaw K r X E) := (read_clauses _ ρ).mp ((read_clauses _ ρ).mpr b)
  let Q := reading R.toRaw K r X E
  have frame : Sentence.Local.Frame R.M Q := by
    refine ⟨R.less,R.z,R.s,funext fun _ => funext fun _ => R.get _ _,?_,?_⟩
    · intro f g df dg
      apply ((lift dX).subst (df.pair dg)).of_eq
      intro i
      rw [← R.p]
      exact (Sentence.decode_eq R.toRaw X _ _).symm
    · intro f g h j df dg dh dj
      apply ((lift dE).subst ((df.pair dg).pair (dh.pair dj))).of_eq
      intro i
      rw [← R.p]
      exact (Sentence.decode_eq R.toRaw E _ _).symm
  exact frame.param_induction b' internal cert (fun _ h => w _ (m.closed p (eq ▸ h))) _ (lift dA)

#print axioms block_induction
end OmegaY.PTO.Gap.Param
