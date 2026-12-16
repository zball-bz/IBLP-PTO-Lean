import GapNext.JointSeparation

/-! The union satisfies exactly the outer base by finite containment and
downward closure. In particular regularity is established for each actual set. -/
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

theorem ext (x y : F.Obj) (e : ∀ z, F.E z x ↔ F.E z y) : x=y := by
  obtain ⟨b,x,y,rfl,rfl⟩ := F.both x y
  refine congrArg _ (Canonical.ext (F b).M.head x y ?_)
  intro z
  exact (F.mem b _ _).trans ((e _).trans (F.mem b _ _).symm)

theorem empty : ∃ x, ∀ y, ¬F.E y x := by
  obtain ⟨x,_,s⟩ := F.least.1.1
  exact ⟨x,s⟩

theorem pair (x y : F.Obj) : ∃ z, ∀ t, F.E t z ↔ t=x ∨ t=y := by
  obtain ⟨b,x,y,rfl,rfl⟩ := F.both x y
  obtain ⟨z,e⟩ := double_exists (F b).M.head x y
  refine ⟨F.put b z,fun t => ?_⟩
  constructor
  · intro h
    obtain ⟨u,m,rfl⟩ := (F.members b _ _).mp h
    exact ((e _).mp m).imp (congrArg _) (congrArg _)
  rintro (rfl|rfl)
  · exact (F.mem _ _ _).mp ((e _).mpr (.inl rfl))
  exact (F.mem _ _ _).mp ((e _).mpr (.inr rfl))

theorem union (x : F.Obj) : ∃ z, ∀ t, F.E t z ↔ ∃ y, F.E y x ∧ F.E t y := by
  obtain ⟨b,x,rfl⟩ := F.represented x
  obtain ⟨z,e⟩ := PacketTower.unionSet (F b).M.head x
  refine ⟨F.put b z,fun t => ?_⟩
  constructor
  · intro h
    obtain ⟨u,m,rfl⟩ := (F.members b _ _).mp h
    obtain ⟨y,k,l⟩ := (e _).mp m
    exact ⟨_,(F.mem _ _ _).mp k,(F.mem _ _ _).mp l⟩
  rintro ⟨y,k,l⟩
  obtain ⟨v,h,rfl⟩ := (F.members b _ _).mp k
  obtain ⟨u,m,rfl⟩ := (F.members b _ _).mp l
  exact (F.mem _ _ _).mp ((e _).mpr ⟨v,h,m⟩)

theorem regular (x : F.Obj) (e : ∃ y, F.E y x) :
    ∃ y, F.E y x ∧ ∀ z, F.E z y → ¬F.E z x := by
  obtain ⟨b,x,rfl⟩ := F.represented x
  obtain ⟨y,t⟩ := e
  obtain ⟨u,m,rfl⟩ := (F.members b _ _).mp t
  obtain ⟨a,l,p⟩ := Canonical.regular (F b).M.head x ⟨_,m⟩
  refine ⟨_,(F.mem _ _ _).mp l,?_⟩
  intro z h k
  obtain ⟨w,r,rfl⟩ := (F.members b _ _).mp h
  exact p _ r ((F.mem _ _ _).mpr k)

theorem basic (p : Formula) (m : Basic true p) : Valid F.rel (fun _ => True) p := by
  intro σ ζ _
  cases m with
  | ext =>
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    exact F.ext _ _
  | empty =>
    simp (disch := decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
    exact F.empty
  | pair =>
    simp (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,
      update_self,update_of_ne]
    exact F.pair _ _
  | union =>
    simp (disch := decide) only [unionAx,bounded,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    exact F.union _
  | infinity =>
    exact ⟨F.omega,(Head.inductive_real 0 (by decide) (by decide)).mpr
      (by rw [update_self]; exact F.least.1)⟩
  | reg =>
    simp (disch := decide) only [regAx,Real,real_imp,real_all,update_self,update_of_ne]
    exact F.regular _
  | sep m f => exact (real_select f).mpr (F.subset m f σ ζ)
#print axioms basic
end
end Diagram
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

