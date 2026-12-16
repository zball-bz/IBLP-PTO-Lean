import KPLevels.PhaseMinimum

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

structure Frame (H : HeadData V) (k : ℕ) where
  d : U
  r : U
  dom : ∀x, Mem V x d ↔ ∃p : Phase H k, (slot H p).val=x
  cmp : letI := Canonical.numOrder H
        ∀p q : Phase H k, Graph.Entry V r (slot H p).val (slot H q).val ↔ p < q

theorem frame [Nonempty U] (H : HeadData V) (M : KP V) (k : ℕ) : Nonempty (Frame H k) := by
  letI := Canonical.numOrder H
  have test : Def V {id} (fun x => ∃p : Phase H k, (slot H p).val=x) := by
    apply some_phase
    intro Y Δ π m t a
    exact slot_mem a (m _ (Set.mem_singleton _))
  obtain ⟨d,v⟩ := M.separate H.carrier test
  have dom (x) : Mem V x d ↔ ∃p : Phase H k, (slot H p).val=x :=
    (v _).trans (and_iff_right_of_imp (by rintro ⟨p,rfl⟩;exact (H.old _).mp (slot H p).property))
  let R := fun x y => ∃p q : Phase H k, (slot H p).val=x ∧ (slot H q).val=y ∧ p < q
  have t : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by
    unfold R
    apply some_phase
    intro Y Δ π m p a
    apply some_phase
    intro Z Θ ρ n q b
    have l : Map Δ (up {id} id) π := m
    have w : Map Θ Δ ρ := n
    have e := l.trans w
    exact (slot_mem (a.comp _ n) (e.term (ident.fst id))).and
      ((slot_mem b (e.term (.snd _ _))).and (lt_def (a.comp _ n) b))
  obtain ⟨r,e⟩ := M.relation d d (R:=R) (D1.bounded t)
  refine ⟨d,r,dom,fun p q => (e _ _).trans ?_⟩
  constructor
  · rintro ⟨_,_,i,j,m,n,g⟩
    obtain rfl := slot_inj H k (Subtype.ext m)
    obtain rfl := slot_inj H k (Subtype.ext n)
    exact g
  intro g
  exact ⟨(dom _).mpr ⟨p,rfl⟩,(dom _).mpr ⟨q,rfl⟩,p,q,rfl,rfl,g⟩

namespace Frame
variable (D : Frame H k)

theorem has (p : Phase H k) : Mem V (slot H p).val D.d := (D.dom _).mpr ⟨_,rfl⟩

theorem linear : Linear V D.d D.r := by
  letI := Canonical.numOrder H
  constructor
  · intro x m h
    obtain ⟨p,rfl⟩ := (D.dom _).mp m
    exact lt_irrefl _ ((D.cmp p p).mp h)
  · intro x y z m n l p q
    obtain ⟨i,rfl⟩ := (D.dom _).mp m
    obtain ⟨j,rfl⟩ := (D.dom _).mp n
    obtain ⟨s,rfl⟩ := (D.dom _).mp l
    exact (D.cmp _ _).mpr (((D.cmp _ _).mp p).trans ((D.cmp _ _).mp q))
  intro x y m n
  obtain ⟨i,rfl⟩ := (D.dom _).mp m
  obtain ⟨j,rfl⟩ := (D.dom _).mp n
  exact (lt_trichotomy i j).imp (D.cmp _ _).mpr
    (fun v => v.imp (congrArg (fun p => (slot H p).val)) (D.cmp _ _).mpr)

variable [Nonempty U] (M : KP V)

include M in
theorem ranked_point (x : U) (l : Mem V x D.d) : D.linear.order.Good x := by
  letI := Canonical.numOrder H
  let L := D.linear.order
  let P := fun i : Phase H k => L.Bad (slot H i).val
  have d : Higher H P := by
    intro X Γ i w
    have f : FO V Γ (fun x => ∃y, (slot H (i x)).val=y ∧ L.Bad y) :=
      foSome ((FO.small (slot_mem (w.fst id) (.snd _ _))).both
        ((Chain.bad_test M L).first.comp (one_map (.snd _ _))))
    exact f.congr fun x => by simp [P]
  by_contra h
  obtain ⟨i,rfl⟩ := (D.dom x).mp l
  obtain ⟨p,t,m⟩ := least_high M (P:=P) d ⟨i,l,h⟩
  obtain ⟨y,v,q⟩ := Chain.one_worse M t.1 t.2
  obtain ⟨j,rfl⟩ := (D.dom y).mp v.1
  exact m _ ((D.cmp j p).mp v.2.2) ⟨v.1,q⟩

include M in
theorem rank : ∃b f, Rank V D.d D.r b f := by
  let C := D.linear.order
  have seg : C.Segment D.d := ⟨fun _ t => t,fun _ _ _ p => p.1⟩
  have total : TotalOn V D.d C.Ranked := D.ranked_point M
  obtain ⟨b,_,o,m,_⟩ := Chain.assemble M seg total
  obtain ⟨f,u⟩ := M.graph (GapStudy.Separation.ranked C M) total
    (fun _ _ _ _ p q => p.unique M q)
  refine ⟨b,?_⟩
  apply Linear.ranked M (e:=D.linear) (g:=f)
  refine ⟨o,?_,fun i => (m _).trans (exists_congr fun _ => (u _ _).symm),?_⟩
  · intro x
    constructor
    · intro p
      obtain ⟨i,k⟩ := Frame.ranked_point D M x p
      exact ⟨i,(u _ _).mpr ⟨p,k⟩⟩
    rintro ⟨_,p⟩
    exact ((u _ _).mp p).1
  intro x y i j s t
  have p := ((u _ _).mp s).2
  have q := ((u _ _).mp t).2
  exact ⟨⟨by rintro rfl;exact p.unique M q,by rintro rfl;exact p.point M q⟩,p.order M q⟩

#print axioms rank
end Frame
end
end GapStudy.Phases
