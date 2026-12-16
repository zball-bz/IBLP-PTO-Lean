import GapNext.Patch

/-! The actual transition maps between independently built windows.
All representatives of an object have exactly the same image, and no new member is added. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
open NameEval NameEval.Schedule NameEval.Schedule.Clips
open Bare Bare.Reglue
variable {K : Ground V} {b c d : Limit K.toHeadData} {s t : Symbol K.toHeadData 0}

namespace Patch
variable (A : Patch K b) (D : Patch K c) (G : Patch K d)

def In (_A : Patch K b) (s : Symbol K.toHeadData 0) := Live K.toHeadData b s.1

theorem repr (x : A.S.Obj) : ∃ s, A.In s ∧ A.S.name s=x := by
  obtain ⟨i,l,t,h,e⟩ := A.M.rows.cover x
  rw [A.early.stage] at h
  exact ⟨t,l.down h.le,e⟩

theorem eq_test (u : A.In s) (v : A.In t) :
    A.S.name s=A.S.name t ↔ same A.R s t := by
  rw [A.S.eq_name,show A.S.same = (A.active.table K.vl).same from congrArg Table.same A.tab]
  exact Clips.Solution.on_pair u v

theorem child_test : A.S.child s t ↔ Schedule.child A.R s t := by
  rw [show A.S.child = (A.active.table K.vl).child from congrArg Table.child A.tab]
  rfl

theorem lower (u : A.In t) (h : A.S.child s t) : A.In s :=
  Live.down u (A.active.prior ((A.child_test).mp h)).le

theorem compatible (u : A.In s) (v : A.In t) (u' : D.In s) (v' : D.In t) :
    A.S.name s = A.S.name t ↔ D.S.name s = D.S.name t :=
  (A.eq_test u v).trans ((same_name A.active D.active u v u' v').trans (D.eq_test u' v').symm)

theorem edges (v : A.In t) (v' : D.In t) : A.S.child s t ↔ D.S.child s t :=
  A.child_test.trans ((same_child A.active D.active v v').trans D.child_test.symm)

theorem monotone (l : b ≤ c) (u : A.In s) : D.In s := Live.mono u l

variable (l : b ≤ c)

noncomputable def up (_l : b ≤ c) (x : A.S.Obj) := D.S.name (A.repr x).choose

theorem up_name (u : A.In s) : A.up D l (A.S.name s)=D.S.name s := by
  obtain ⟨v,e⟩ := (A.repr (A.S.name s)).choose_spec
  exact (A.compatible D v u (A.monotone D l v) (A.monotone D l u)).mp e

theorem inj : Injective (A.up D l) := by
  intro x y h
  obtain ⟨s,u,rfl⟩ := A.repr x
  obtain ⟨t,v,rfl⟩ := A.repr y
  rw [A.up_name D l u,A.up_name D l v] at h
  exact (A.compatible D u v (A.monotone D l u) (A.monotone D l v)).mpr h

theorem up_members (x : A.S.Obj) (z : D.S.Obj) :
    Mem D.P z (A.up D l x) ↔ ∃ y, Mem A.P y x ∧ A.up D l y=z := by
  obtain ⟨t,v,rfl⟩ := A.repr x
  have n := A.monotone D l v
  rw [A.up_name D l v,D.M.rows.member,D.S.mem_iff,A.M.rows.member]
  constructor
  · rintro ⟨u,p,rfl⟩
    have h := (A.edges D v n).mpr p
    exact ⟨_,(A.S.mem_iff _ _).mpr ⟨u,h,rfl⟩,A.up_name D l (A.lower v h)⟩
  rintro ⟨y,h,rfl⟩
  obtain ⟨u,p,rfl⟩ := (A.S.mem_iff _ _).mp h
  exact ⟨_,(A.edges D v n).mp p,(A.up_name D l (A.lower v p)).symm⟩

theorem up_mem (x y : A.S.Obj) :
    Mem A.P x y ↔ Mem D.P (A.up D l x) (A.up D l y) := by
  rw [A.up_members D l]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => A.inj D l e ▸ h⟩

theorem up_id (x : A.S.Obj) : A.up A le_rfl x=x :=
  (A.repr x).choose_spec.2

theorem up_trans (r : c ≤ d) (x : A.S.Obj) :
    D.up G r (A.up D l x) = A.up G (l.trans r) x := by
  obtain ⟨s,m,rfl⟩ := A.repr x
  rw [A.up_name D l m,D.up_name G r (A.monotone D l m),A.up_name G _ m]

theorem up_old (x : Old V) : A.up D l (A.copy.e x).val=(D.copy.e x).val := by
  rw [A.old,D.old]
  exact A.up_name D l (s:=(baseDigit K.toHeadData 0 (earlyBirth K.toHeadData K.vl x),x))
    (.inl rfl)

theorem up_carrier : A.up D l A.M.head.carrier=D.M.head.carrier := by
  apply Canonical.ext D.M.head
  intro z
  rw [A.up_members D l,← D.M.head.old]
  constructor
  · rintro ⟨y,m,rfl⟩
    obtain ⟨x,e⟩ := A.copy.e.surjective ⟨y,(A.M.head.old _).mpr m⟩
    have f : (A.copy.e x).val=y := congrArg Subtype.val e
    rw [←f,A.up_old D l]
    exact (D.copy.e x).property
  intro u
  obtain ⟨x,e⟩ := D.copy.e.surjective ⟨z,u⟩
  exact ⟨_,(A.M.head.old _).mp (A.copy.e x).property,(A.up_old D l x).trans (congrArg Subtype.val e)⟩

theorem up_height : A.up D l A.M.head.height=D.M.head.height := by
  have t (x) : A.up D l (A.M.idx (A.M.base x))=D.M.idx (D.M.base x) := by
    rw [A.M.agree A.query A.copy,D.M.agree D.query D.copy,A.up_old D l]
  apply Canonical.ext D.M.head
  intro z
  rw [A.up_members D l,D.M.heights_iff D.query D.copy]
  constructor
  · rintro ⟨y,m,rfl⟩
    obtain ⟨x,rfl⟩ := (A.M.heights_iff A.query A.copy _).mp m
    exact ⟨x,(t x).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,(A.M.heights_iff A.query A.copy _).mpr ⟨x,rfl⟩,t x⟩

theorem up_omega : A.up D l A.M.head.omega=D.M.head.omega := by
  have e := A.up_old D l (NatPlus.wObj K.toHeadData)
  rw [A.copy.omega,D.copy.omega] at e
  exact e

#print axioms up_members
#print axioms up_old
end Patch
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

