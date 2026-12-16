import RealGap.Closure
import Bridge.Reflection

/-! No named program tests are needed as hypotheses for the closure
lemma. They can be given their intended definitions without changing
the membership relation, the ordinals, or any valuation graph. -/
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

open Levels.History
theorem closure [Fintype I] (M : Ground V)
    (s : ∀ i, Small₂ V (F i)) {t p : U} (ht : Mem V t M.height) (hp : Mem V p M.carrier) :
    ∃ δ B, Mem V t δ ∧ Mem V δ M.height ∧ Mem V M.omega δ ∧ Endpoint.Limit V δ ∧
      Mem V B M.carrier ∧ Mem V p B ∧ Head.Trans V B ∧
      (∃ g, Runs V δ g B) ∧
      ∀ i x, Mem V x B → (∃ y, Mem V y M.carrier ∧ F i x y) →
        ∃ y, Mem V y B ∧ F i x y := by
  let H := M.toHeadData
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨K⟩ := (base_iff (V:=TestExtension.extend H)).mp (fun p b =>
    (TestExtension.valid (TestExtension.agrees H) (TestExtension.sentences
      (GapStudy.base_in b 0 true))).mp (base_iff.mpr ⟨M⟩ p b))
  have e : K.height = M.height := (M.nameHeight _).mp ((K.nameHeight _).mpr rfl)
  have f : K.carrier = M.carrier := (M.nameA _).mp ((K.nameA _).mpr rfl)
  have g : K.omega = M.omega := (M.nameOmega _).mp ((K.nameOmega _).mpr rfl)
  have small : ∀ i, Small₂ (TestExtension.extend H) (F i) := by
    intro i X Γ u v l r
    obtain ⟨q,b,env,h,m⟩ := s i l r
    refine ⟨q,b,env,h,fun x => ?_⟩
    exact (TestExtension.real (TestExtension.agrees H) (TestExtension.matrix b)).symm.trans (m x)
  rw [←e,←f,←g]
  exact close_raw K (TestExtension.extension_named _ _) small
    (t:=t) (p:=p) (by rw [e]; exact ht) (by rw [f]; exact hp)

end

open Levels.History
variable {c g d a b w t v f i x y p : U}

/-- A nonzero limit carrier is closed under formation of ordered pairs
and adjoining a single element. No ordinal of the ambient model is
assumed externally well-founded. -/
theorem limit_closed (H : HeadData V) (q : Runs V c g b) (ne : Mem V H.omega c)
    (lim : Endpoint.Limit V c) : Closed V b := by
  obtain ⟨L,D⟩ := PacketTower.family H q
  obtain ⟨_,_,row⟩ := q.2.2.2.2
  have e := D.unique row
  have before (u) (m : Mem V u b) : ∃ j, Mem V j c ∧ Mem V u (L j) := by
    obtain ⟨i,h,v,_,_,r,z⟩ := ((q.2.2.2.1 _ _ _ _ row).2.2.2.2.1
      ⟨fun h => h _ ne,lim.no H q.1⟩ _).mp m
    exact ⟨_,h,D.unique r ▸ z⟩
  apply Room.closed H
  intro x y l r
  obtain ⟨i,mi,h⟩ := before _ l
  obtain ⟨j,mj,t⟩ := before _ r
  have both : ∃ k, Mem V k c ∧ Mem V x (L k) ∧ Mem V y (L k) := by
    by_cases s : Mem V i j
    · exact ⟨j,mj,D.nested H _ _ s (.inl mj) _ h,t⟩
    by_cases a : Mem V j i
    · exact ⟨i,mi,h,D.nested H _ _ a (.inl mi) _ t⟩
    obtain rfl := compareIn H q.1 mi mj s a
    exact ⟨i,mi,h,t⟩
  obtain ⟨k,m,hk,t'⟩ := both
  obtain ⟨u,a,p⟩ := lim.succ H q.1 m
  obtain ⟨v,l,s⟩ := lim.succ H q.1 a
  exact ⟨_,_,_,hk,t',(D.step H (.inl a) p (D.trans H k (.inl m))).1,
    (D.step H (.inl l) s (D.trans H u (.inl a))).1,by rw [e]; exact D.nested H _ _ l (.inr rfl)⟩

/-- The restriction of a valuation domain to the transitive carrier
already satisfies the append axioms. Its completeness is the upstream
least-missing-internal-length argument. -/
theorem tuples_in (H : HeadData V) (tr : Head.Trans V a) (w : Mem V H.omega a)
    (cl : Closed V a) (dom : Val.Domain V a d) (m : Mem V f d) : Mem V f a := by
  obtain ⟨e,sub⟩ := Window.cut_set H (BoundedDef.Def.mem PacketTower.ident (.const a)) d
  have l : Val.Local V a e := by
    refine ⟨fun _ t => (dom.1 _).mp ((sub _).mp t).1,?_,?_⟩
    · obtain ⟨z,u,h⟩ := H.least.1.1
      exact ⟨z,(sub _).mpr ⟨(dom.1 _).mpr (empty_to H h),tr _ w _ u⟩,h⟩
    intro v hv x hx
    obtain ⟨r,l⟩ := (sub _).mp hv
    have fn := (dom.1 v).mp r
    obtain ⟨k,s,g⟩ := cl.append H tr w l fn hx
    exact ⟨k,(sub _).mpr ⟨(dom.1 _).mpr (append_to H fn hx g),s⟩,g⟩
  exact ((sub _).mp (Val.Bounded.full H l ((dom.1 _).mp m))).2

theorem tuple_subset (dA : Val.Domain V a d) (dB : Val.Domain V b w)
    (sub : PacketTower.Below V a b) (m : Mem V f d) : Mem V f w := by
  obtain ⟨n,h,l,r⟩ := (dA.1 f).mp m
  exact (dB.1 _).mpr ⟨n,h,l,fun i y e => sub y (r i y e)⟩

theorem tuple_back (dA : Val.Domain V a d) (dB : Val.Domain V b w)
    (tr : Head.Trans V b) (m : Mem V f d) (r : Mem V f b) : Mem V f w := by
  obtain ⟨n,h,l,_⟩ := (dA.1 f).mp m
  refine (dB.1 _).mpr ⟨n,h,l,?_⟩
  rintro i y ⟨z,u,k⟩
  obtain ⟨q,m,t⟩ := k.coords.mpr (.inr (rfl : y=y))
  exact tr _ (tr _ (tr _ r _ u) _ m) _ t

#print axioms closure
#print axioms limit_closed
#print axioms tuples_in
#print axioms tuple_subset
#print axioms tuple_back
end GapStudy.RealGap.Skolem
