import GapNext.Extensions

/-! The direct limit of the clipped quotients is a metatheoretic quotient of
their disjoint union. Every represented element retains exactly its earlier members. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
open Bare Bare.Reglue
variable {K : Ground V}
abbrev Diagram (K : Ground V) := ∀ b : Limit K.toHeadData, Patch K b
namespace Diagram
variable (F : Diagram K) {b c d : Limit K.toHeadData}
noncomputable section

abbrev Pt := Σ b, (F b).S.Obj

def Equal (x y : F.Pt) :=
  ∃ d, ∃ (i : x.1 ≤ d) (j : y.1 ≤ d), (F x.1).up (F d) i x.2 = (F y.1).up (F d) j y.2

theorem eq_iff {x y : F.Pt} (l : x.1 ≤ d) (r : y.1 ≤ d) :
    F.Equal x y ↔ (F x.1).up (F d) l x.2 = (F y.1).up (F d) r y.2 := by
  refine ⟨?_,fun h => ⟨_,l,r,h⟩⟩
  rintro ⟨c,m,n,e⟩
  have t := congrArg ((F c).up (F (max c d)) (le_max_left ..)) e
  apply (F d).inj (F (max c d)) (le_max_right ..)
  rw [Patch.up_trans,Patch.up_trans] at t ⊢
  exact t

theorem trans {x y z : F.Pt} (a : F.Equal x y) (s : F.Equal y z) : F.Equal x z := by
  let d := max (max x.1 y.1) z.1
  have i : x.1 ≤ d := (le_max_left ..).trans (le_max_left ..)
  have j : y.1 ≤ d := (le_max_right ..).trans (le_max_left ..)
  have k : z.1 ≤ d := le_max_right ..
  exact ⟨d,i,k,((F.eq_iff i j).mp a).trans ((F.eq_iff j k).mp s)⟩

def shape : Setoid F.Pt :=
  ⟨F.Equal,fun x => ⟨x.1,le_rfl,le_rfl,rfl⟩,
    fun ⟨d,i,j,e⟩ => ⟨d,j,i,e.symm⟩,fun h k => F.trans h k⟩

abbrev Obj := Quotient F.shape
def put (b : Limit K.toHeadData) (x : (F b).S.Obj) : F.Obj := Quotient.mk F.shape ⟨b,x⟩

theorem equal {x : (F b).S.Obj} {y : (F c).S.Obj} (l : b ≤ d) (r : c ≤ d) :
    F.put b x=F.put c y ↔ (F b).up (F d) l x = (F c).up (F d) r y :=
  Quotient.eq.trans (F.eq_iff (x:=⟨b,x⟩) (y:=⟨c,y⟩) l r)

theorem inject (b : Limit K.toHeadData) : Injective (F.put b) :=
  fun _ _ h => (F b).inj (F b) le_rfl ((F.equal le_rfl le_rfl).mp h)

theorem move (l : b ≤ c) (x : (F b).S.Obj) :
    F.put c ((F b).up (F c) l x) = F.put b x :=
  (F.equal le_rfl l).mpr ((F c).up_id _)

theorem represented (x : F.Obj) : ∃ b y, F.put b y=x := by
  obtain ⟨⟨b,y⟩,rfl⟩ := Quotient.mk_surjective x
  exact ⟨b,y,rfl⟩

def E (x y : F.Obj) :=
  ∃ b u v, Mem (F b).P u v ∧ F.put b u=x ∧ F.put b v=y

theorem members (b : Limit K.toHeadData) (y : (F b).S.Obj) (x : F.Obj) :
    F.E x (F.put b y) ↔ ∃ u, Mem (F b).P u y ∧ F.put b u=x := by
  constructor
  · rintro ⟨c,u,v,h,rfl,e⟩
    let d := max c b
    have l : c ≤ d := le_max_left ..
    have r : b ≤ d := le_max_right ..
    have t := ((F c).up_mem (F d) l _ _).mp h
    rw [(F.equal l r).mp e] at t
    obtain ⟨z,m,q⟩ := ((F b).up_members (F d) r _ _).mp t
    exact ⟨z,m,(F.equal r l).mpr q⟩
  rintro ⟨u,h,rfl⟩
  exact ⟨b,u,y,h,rfl,rfl⟩

theorem mem (b : Limit K.toHeadData) (x y : (F b).S.Obj) :
    Mem (F b).P x y ↔ F.E (F.put b x) (F.put b y) := by
  rw [F.members]
  exact ⟨fun m => ⟨_,m,rfl⟩,fun ⟨z,m,e⟩ => F.inject b e ▸ m⟩

theorem down (b : Limit K.toHeadData) (x : (F b).S.Obj) (z : F.Obj) (l : F.E z (F.put b x)) :
    ∃ y, F.put b y=z := ((F.members b x z).mp l).imp fun _ h => h.2

theorem both (x y : F.Obj) : ∃ b u v, F.put b u=x ∧ F.put b v=y := by
  obtain ⟨b,u,rfl⟩ := F.represented x
  obtain ⟨c,v,rfl⟩ := F.represented y
  exact ⟨max b c,_,_,F.move (le_max_left ..) u,F.move (le_max_right ..) v⟩

#print axioms members
#print axioms mem
end
end Diagram
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

