import Carry.BareStep

/-! Consequences available at the open cut, before collection. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open OneY.PairPTO.Calibration Levels.History
variable {n : ℕ} {R : U}

theorem begin_times (e : Pos H i j c) (z : Index.Zero V j) :
    Index.Times V H.height i c := by
  obtain ⟨A⟩ := Endpoint.Block.ofPrefix e.cert
  refine ⟨H.height_ord,((H.ordinals _).mp e.left).2,A.ord,A.graph,?_,?_,A.onto,A.cmp⟩
  · intro k h
    obtain ⟨u,v,r,l,h',d⟩ := A.clean k h
    exact ⟨u,v,r,⟨l.2.resolve_right (fun m => z _ m.2),l.1⟩,h',d⟩
  exact fun _ _ m => A.total _ _ ⟨m.2,.inl m.1⟩

theorem lower_model (M : Ground V) (s : NoBound M.toHeadData (n+2)) :
    Global M.toHeadData (n+1) := by
  let H := M.toHeadData
  obtain ⟨R,r,_⟩ := Check.in_omega H (n+1)
  obtain ⟨q,k,z⟩ := PacketTower.zero H
  have m := H.height_ord.1 _ (omega_below H) _ k
  obtain ⟨p,u⟩ := (one_instance M r).2.1.mp s q m
  obtain ⟨c,h,D,_⟩ := unroll M r u m
  have l := begin_times h z
  by_cases b : n=0
  · subst n; exact first M
  have ht := above_height H r (by omega) l
  obtain ⟨g,u,d⟩ := drop_last H D.F.run (prod_open l (height_open H)) (fun y => y _ ht)
  obtain ⟨v,t,e⟩ := D.headRow
  exact ⟨R,c,g,D.last,r,l,u,.inr ⟨v,t,(d _ ht _ _ _).mp e⟩⟩

theorem between (n : ℕ) (φ : Formula) :
    (Derives (Readback.thin ∅) (plus (n+1)) φ → Derives (Readback.thin ∅) (loose n) φ) ∧
    (Derives (Readback.thin ∅) (loose n) φ → Derives (Readback.thin ∅) (minus (n+2)) φ) := by
  constructor
  · apply transfer (fun _ h => plus_pure h) (fun _ h => loose_pure h)
    intro U _ W h
    obtain ⟨M,s⟩ := (loose_models n).mp h
    exact (plus_models _).mpr ⟨M,lower_model M s⟩
  apply transfer (fun _ h => loose_pure h) (fun _ h => minus_pure h)
  intro U _ W h
  have b := (models (by omega : 0<n+2)).mp h
  exact fun p e => (one_more_models n).mpr b p (.inr e)

theorem open_bounds (n : ℕ) :
    OneY.PairPTO.seedRank (n+2) ≤ pto (loose n) ∧
    pto (loose n) ≤ OneY.PairPTO.seedRank (n+3) := by
  have f := integer_points (n:=n+1) (by omega)
  have g := integer_points (n:=n+2) (by omega)
  exact ⟨f.2.symm.trans_le (pto_le fun Q p =>
    otp_le (Q:=Q) ((between n _).1 p)),(pto_le fun Q p =>
    otp_le (Γ:=minus (n+2)) (Q:=Q) ((between n _).2 p)).trans_eq g.1⟩

theorem strict_instance {Q : Declared.Order} (h : proves (loose n) Q) :
    Q.otp < OneY.PairPTO.seedRank (n+3) :=
  local_strict (by omega : 0<n+2) ((between n _).2 h)

theorem open_limit :
    (⨆ m, pto (loose m))=OneY.PairPTO.alpha := by
  apply le_antisymm
  · apply ciSup_le
    intro m
    exact (open_bounds m).2.trans ((OneY.PairPTO.alpha_lub 3).1 ⟨m,rfl⟩)
  apply (OneY.PairPTO.alpha_lub 2).2
  have b : BddAbove (Set.range fun m => pto (loose m)) :=
    ⟨OneY.PairPTO.alpha,by
      rintro _ ⟨m,rfl⟩
      exact (open_bounds m).2.trans ((OneY.PairPTO.alpha_lub 3).1 ⟨m,rfl⟩)⟩
  rintro _ ⟨m,rfl⟩
  exact (open_bounds m).1.trans (le_ciSup b m)

#print axioms lower_model
#print axioms between
#print axioms open_bounds
#print axioms strict_instance
#print axioms open_limit
end OmegaY.PTO.Gap.Thin.Bare.Reglue
