import GapNext.JointHead

/-! Pull a purported enumeration into the very window containing it.
Transfer of constructible histories is by syntactic absoluteness, including nonstandard codes. -/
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

theorem no : ¬∃ f, Graph.Surj F.rel f F.omega F.height := by
  rintro ⟨f,m,t⟩
  obtain ⟨b,g,rfl⟩ := F.represented f
  rw [←F.om b] at m
  rw [←F.ht b] at t
  let L := (F.window b).toPassage
  apply (F b).no
  refine ⟨g,(L.onDomain _ _).mpr m,?_⟩
  intro y
  refine (F.mem b _ _).trans ((t _).trans ?_)
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨⟨i,rfl⟩,_⟩ := L.entry_coords (f:=g) e
    exact ⟨_,(L.entry _ _ _).mpr e⟩
  rintro ⟨x,e⟩
  exact ⟨_,(L.entry _ _ _).mp e⟩

theorem omega_back (b : Limit K.toHeadData) (x : Old (F b).P)
    (h : part F.rel 7 (F.old b x) (F.old b x)) : part (F b).P 7 x x :=
  ((F b).M.head.nameOmega x.val).mpr (F.inject b ((show F.put b x.val=F.omega from h).trans (F.om b).symm))

def ground : Bare.Ground F.rel :=
  let b := start K
  let w := NatPlus.wObj (F b).M.head
  ⟨F.head,iso_ac (F.old b) (F.faithfulOld b) w (F b).ground.ac,
    iso_hc (F.old b) (F.faithfulOld b) (F b).ground.hc (F.omega_back b),
    iso_vl (F.old b) (F.faithfulOld b) w (F b).ground.vl,F.no⟩

theorem localHist : LocalHist F.rel := by
  intro z h
  obtain ⟨b,x,rfl⟩ := F.represented z
  obtain ⟨g,d,e⟩ := (F b).localHist _ ((F.ordinal b _).mpr h)
  exact ⟨_,_,((F.window b).history_absolute F.head _ _ _).mp e⟩

theorem constructible : Constructible Truth.checks F.rel := by
  intro z
  obtain ⟨b,x,rfl⟩ := F.represented z
  obtain ⟨i,g,d,e,m⟩ := (F b).cover x
  exact ⟨F.put b i,F.put b g,F.put b d,by
    rw [Truth.local_exact]
    exact ((F.window b).history_absolute F.head _ _ _).mp e,(F.mem _ _ _).mp m⟩

#print axioms ground
#print axioms localHist
#print axioms constructible
end
end Diagram
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

