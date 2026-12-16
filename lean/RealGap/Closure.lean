import RealGap.Growth

/-! Closure under a finite family of bounded witness requests.
The supremum is taken *inside* the old ordinal interval, using
bounded minimization and the no-enumeration axiom. -/

namespace GapStudy.RealGap.Skolem
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.Canonical OmegaY.PTO.Gap.Thin.HeadClock
open OmegaY.PTO.Gap.Thin.HullClosure OmegaY.PTO.Gap.Thin.HullTriangle
open OmegaY.PTO.Gap.Thin.BoundedDef Function
variable {U X I : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {A : Raw (Tests V)}
    {vl : Constructible Truth.checks (part V)}
    {R : U → U → Prop} {F : I → U → U → Prop}
noncomputable section

theorem least_bound (C : Resources H A) {b : Num V → Cut H}
    (w : Known H {nat} b) :
    ∃ u : Cut H, (∀ i, b i ≤ u) ∧ ∀ v, (∀ i, b i ≤ v) → u ≤ v := by
  let Γ := ({label} : Set (Cut H → U))
  have lt : Term Γ label := .inl rfl
  obtain ⟨_,z⟩ := cuts H
  have m : Def V Γ (fun u => ∀ i, b i ≤ u) := by
    have d : Known H (up Γ nat) (fun z : Cut H × Num V => b z.2) := by
      apply BoundedDef.Eval.comp w Prod.snd
      rintro _ rfl
      exact Term.snd _ _
    have dd : Def V (up Γ nat) (fun z : Cut H × Num V => b z.2 ≤ z.1) := by
      apply BoundedDef.Eval.bind d z (S:=fun p => p.2 ≤ p.1.1)
      exact cut_le (f:=Prod.snd) (g:=fun z : (Cut H × Num V) × Cut H => z.1.1) (Term.snd _ _) ((lt.fst nat).fst label)
    exact dd.all (BoundedDef.numbers H)
  exact least_cut m (boundOfListed C.lists C.projections A C.no w)

def Resolves (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (F : I → U → U → Prop) (u : Cut H) := ∀ i, Closes H vl (F i) u u

theorem closed_cut [Fintype I] (M : Ground V) (names : BareRun.Named M.toHeadData)
    (s : ∀ i, Small₂ V (F i)) (z : O M.toHeadData) :
    ∃ δ : Cut M.toHeadData, z < atCut δ ∧
      Endpoint.Limit V (label δ) ∧ Resolves M.toHeadData M.vl F δ := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨A,h,law,mix,_⟩ := names.arithmetic
  obtain ⟨L⟩ := HullCatalog.listings H M.hc M.vl
  obtain ⟨P⟩ := EdgeCode.projections names.frame A h.zero h.succ law mix
  let C : Resources H A := ⟨L,P,M.no⟩
  have solved := growth (vl:=M.vl) C M.hc s
  obtain ⟨u,l⟩ := higher_than z
  obtain ⟨f,r,g⟩ := select_cut (Grow H M.vl F) solved.test solved.total
  obtain ⟨b,d,start,go⟩ := HullClosure.iterate names.frame h u f r
  obtain ⟨δ,cap,best⟩ := least_bound C d
  have step (i : Num V) : Grow H M.vl F (b i) (b (A.S i)) := by
    rw [go]
    exact g _
  have small (i) : b i < δ := (step i).1.trans_le (cap _)
  have inside (x : O H) (t : x < atCut δ) : ∃ i, x < atCut (b i) := by
    by_cases a : γ H < x.val
    · let v : Cut H := ⟨x.val,a,x.property⟩
      by_contra hn
      apply (show v < δ from t).not_ge
      exact best v (fun i => le_of_not_gt (fun y => hn ⟨i,y⟩))
    exact ⟨A.zero,(le_of_not_gt a).trans_lt (b _).property.1⟩
  have larger : z < atCut δ := by
    rw [←start] at l
    exact l.trans (show atCut (b A.zero) < atCut δ from small _)
  refine ⟨δ,larger,?_,?_⟩
  · intro x m
    have old := H.height_ord.1 _ δ.property.2 _ m
    obtain ⟨t,rfl⟩ := (HullTriangle.bounded H x).mp old
    obtain ⟨i,q⟩ := inside t m
    exact ⟨label (b i),q,small i⟩
  intro i x p r
  obtain ⟨j,c⟩ := inside (earlyBirth H M.vl x) ((early_iff H M.vl x _).mp p)
  obtain ⟨y,k,e⟩ := (step j).2 i x ((early_iff H M.vl x _).mpr c) r
  exact ⟨y,here_mono (cap _) k,e⟩

theorem transitive (H : HeadData V) (u : Cut H) : Head.Trans V (carrier H vl u).val := by
  intro x m y n
  let X : Old V := ⟨x,H.closed (carrier H vl u).property m⟩
  let Y : Old V := ⟨y,H.closed X.property n⟩
  have l := earlyBirth_mem H vl (x:=Y) (y:=X) n
  exact (early_iff H vl Y (atCut u)).mpr (l.trans ((early_iff H vl X _).mp m))

theorem close_raw [Fintype I] (M : Ground V) (names : BareRun.Named M.toHeadData)
    (s : ∀ i, Small₂ V (F i)) {t p : U} (ht : Mem V t M.height) (hp : Mem V p M.carrier) :
    ∃ δ B, Mem V t δ ∧ Mem V δ M.height ∧ Mem V M.omega δ ∧ Endpoint.Limit V δ ∧
      Mem V B M.carrier ∧ Mem V p B ∧ Head.Trans V B ∧
      (∃ g, Levels.History.Runs V δ g B) ∧
      ∀ i x, Mem V x B → (∃ y, Mem V y M.carrier ∧ F i x y) →
        ∃ y, Mem V y B ∧ F i x y := by
  let H := M.toHeadData
  let X : Old V := ⟨p,(H.old _).mpr hp⟩
  obtain ⟨z,rfl⟩ := (HullTriangle.bounded H t).mp ht
  obtain ⟨δ,l,lim,resolve⟩ := closed_cut M names s (max z (earlyBirth H M.vl X))
  obtain ⟨high,inB⟩ := max_lt_iff.mp l
  let B := carrier H M.vl δ
  refine ⟨label δ,B.val,high,δ.property.2,δ.property.1,lim,
    (H.old _).mp B.property,(early_iff H M.vl X _).mpr inB,transitive H δ,?_,?_⟩
  · obtain ⟨d,v,c,g,b,r,k⟩ := early_spec H M.vl (atCut δ)
    have u := HullCatalog.transfer H r
    have w := ((HullCatalog.window H).record _ _ _ _ _).mp k
    obtain ⟨h,_,m⟩ := Levels.History.restrict H u w
    exact ⟨h,m⟩
  rintro i x m ⟨y,a,e⟩
  let Y : Old V := ⟨x,H.closed B.property m⟩
  obtain ⟨q,w,h⟩ := resolve i Y m ⟨⟨y,(H.old _).mpr a⟩,e⟩
  exact ⟨q.val,w,h⟩

end
#print axioms least_bound
#print axioms closed_cut
#print axioms transitive
#print axioms close_raw
end GapStudy.RealGap.Skolem
