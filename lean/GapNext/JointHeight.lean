import GapNext.JointGround

/-! The union has class height a·2. Every summand is covered by some old
window and all certificates remain genuine after moving to the union. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
open Bare Bare.Reglue
variable {K : Ground V}
namespace Diagram
variable (F : Diagram K) {b c d : Limit K.toHeadData}
noncomputable section

open GapStudy.RealGap

theorem lift_sum {x y : (F b).S.Obj} (m : Mem (F b).P x (F b).M.head.height)
    (s : Thin.Index.Plus (F b).P (F b).M.head.height x y) :
    Thin.Index.Plus F.rel F.height (F.put b x) (F.put b y) := by
  let G := (F b).M.head
  let L := (F.window b).toPassage
  obtain ⟨t,h,_⟩ := Check.in_omega G 1
  have p := (pos_sum G h m).mpr s
  have n := (L.numeral _ _).mp h
  have u : Mem F.rel (F.put b x) F.height := by rw [←F.ht b]; exact (F.mem _ _ _).mp m
  obtain ⟨g,e⟩ := asPrefix.mp p.cert
  apply (pos_sum F.head n u).mp
  refine ⟨num_old F.head n,u,asPrefix.mpr ⟨F.put b g,?_⟩⟩
  change ChartAt F.rel F.height _ _ _ _
  rw [←F.ht b]
  exact (Passing.code L _ _ _ _ _).mp e

theorem spread (x : Old V) (b : Limit K.toHeadData) :
    F.put b ((F b).copy.e x).val =
      F.put (start K) ((F (start K)).copy.e x).val :=
  F.stable (fun c => ((F c).copy.e x).val) (fun _ _ h => Patch.up_old _ _ h x) b

theorem add (x : F.Obj) (m : Mem F.rel x F.height) :
    ∃ y, Thin.Index.Plus F.rel F.height x y := by
  let d := start K
  obtain ⟨u,n,rfl⟩ := (F.members d (F d).M.head.height x).mp m
  obtain ⟨j,rfl⟩ := ((F d).M.heights_iff (F d).query (F d).copy _).mp n
  obtain ⟨b,h⟩ := cofinal K j
  obtain ⟨y,e⟩ := (F b).sum j h
  have u : Mem (F b).P ((F b).copy.e (obj K.toHeadData j)).val (F b).M.head.height := by
    rw [←(F b).M.agree (F b).query (F b).copy]
    exact ((F b).M.heights_iff (F b).query (F b).copy _).mpr ⟨_,rfl⟩
  rw [(F d).M.agree (F d).query (F d).copy]
  exact ⟨_,F.spread _ b ▸ F.lift_sum u e⟩

theorem classify (x : F.Obj) (h : Head.Ord F.rel x) : Mem F.rel x F.height ∨
    ∃ j, Mem F.rel j F.height ∧ Thin.Index.Plus F.rel F.height j x := by
  obtain ⟨b,y,rfl⟩ := F.represented x
  rcases (F b).classify ((F.ordinal b y).mpr h) with m|⟨j,_,s⟩
  · left; rw [←F.ht b]; exact (F.mem b _ _).mp m
  have u : Mem (F b).P ((F b).copy.e (obj K.toHeadData j)).val (F b).M.head.height := by
    rw [←(F b).M.agree (F b).query (F b).copy]
    exact ((F b).M.heights_iff (F b).query (F b).copy _).mpr ⟨_,rfl⟩
  exact .inr ⟨_,by rw [←F.ht b];exact (F.mem b _ _).mp u,F.lift_sum u s⟩

theorem layers : Layers F.ground.toHeadData :=
  ⟨F.constructible,F.localHist,F.add,F.classify⟩

#print axioms add
#print axioms classify
#print axioms layers
end
end Diagram
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

