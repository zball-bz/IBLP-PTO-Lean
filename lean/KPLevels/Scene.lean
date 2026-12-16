import KPLevels.RealTheory
import KPLevels.Solve

/-! A model of the three-sorted language. Families are the sets
of reals which the ambient model already has. No set of all these
families is assumed. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse GapStudy.ThreeSort

structure Scene (V : Relation U) where
  kp : KP V
  H : HeadData V
  D : U
  reals : AllReals V H.omega D
  ranked : Ranking V D H.omega

theorem Schema.scene [Nonempty U] (h : Models V RankedL) : Nonempty (Scene V) := by
  have y : Models V Marked := fun _ l => h _ (.inr l)
  obtain ⟨M,l,w,a,z,n,q,e,t⟩ := marked_models.mp y
  have r : Ranking V a w := (rankAll_valid (a:=a) (w:=w) (fun x => (t x x).2.2.1)
    (fun x => (t x x).2.2.2.1)).mp (h _ (.inl rfl))
  obtain ⟨d,f,u,v⟩ := M.reals l n q
  have k := r.transport M v
  obtain ⟨G,_,_,g⟩ := M.named_ground l n q e
  rw [t.reduces]
  refine ⟨M.retag _ _ _,G.toHeadData,d,?_,?_⟩
  · rw [g];exact u
  rw [g];exact fun D R p e => k D R p ⟨e.irrefl,e.trans,e.total⟩

namespace Scene
variable (B : Scene V)

abbrev R := Inside V B.D
abbrev F := {x : U // Sub V x B.D}

def model : ThreeSort.Model where
  N := Reduct.Num V
  R := B.R
  F := B.F
  num := Joint.Old.numbers B.H
  real := ⟨⟨B.H.omega,(B.reals _).mpr (fun _ m => m)⟩⟩
  fam := ⟨⟨B.D,fun _ h => h⟩⟩
  pred := Eliminate.relation B.H
  lower i x := Mem V i.val x.val
  upper x F := Mem V x.val F.val
  real_ext := by
    intro x y p
    apply Subtype.ext
    apply B.kp.facts.ext
    intro i
    by_cases m : Mem V i B.H.omega
    · exact p ⟨i,(B.H.numbers _).mpr m⟩
    exact iff_of_false (fun g => m (((B.reals _).mp x.property) _ g))
      (fun g => m (((B.reals _).mp y.property) _ g))
  fam_ext := by
    intro x y p
    apply Subtype.ext
    apply B.kp.facts.ext
    intro i
    by_cases m : Mem V i B.D
    · exact p ⟨i,m⟩
    exact iff_of_false (fun g => m (x.property _ g)) (fun g => m (y.property _ g))

theorem all_reals : Arithmetic.Reals B.model = Reduct.Reals V := by
  funext P
  apply propext
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,fun _ m => (B.H.numbers _).mpr (((B.reals _).mp x.property) _ m),rfl⟩
  rintro ⟨x,u,rfl⟩
  exact ⟨⟨x,(B.reals _).mpr (fun _ l => (B.H.numbers _).mp (u _ l))⟩,rfl⟩

theorem numeric : Arithmetic.Numeric B.model := by
  unfold Arithmetic.Numeric
  rw [B.all_reals]
  exact Bare.Reglue.arithmetic B.H

def program (k : ℕ) (x y : U) :=
  InFrame V B.H.carrier ((BareRun.formula k).form 0 1 2) (histEnv B.H.omega x y)

theorem test_program (k : ℕ) (u : Term Γ f0) (v : Term Γ f1) :
    Def V Γ (fun z => B.program k (f0 z) (f1 z)) := by
  apply check_frame (σ:=fun j x => histEnv B.H.omega (f0 x) (f1 x) j)
  intro j
  by_cases m : j=0
  · subst j;exact .const _
  by_cases n : j=1
  · subst j;exact u
  simp only [histEnv,m,n,if_false];exact v

theorem program_iff (k : ℕ) (x y : Reduct.Num V) :
    B.program k x.val y.val ↔ Eliminate.relation B.H k x y := by
  let σ : ℕ → Old V := histEnv (NatPlus.wObj B.H) (OldInduction.old B.H x) (OldInduction.old B.H y)
  have e : (fun j => (σ j).val)=histEnv B.H.omega x.val y.val := by
    funext j;unfold σ histEnv;split_ifs <;> rfl
  have fit (i) : frame B.H.carrier (fun j => (σ j).val) (HeadTest.slot i)=(σ i).val := by
    by_cases l : i=0
    · subst i;rfl
    by_cases u : i=1
    · subst i;rfl
    simp (disch:=omega) [frame,HeadTest.slot,l,u]
  unfold program InFrame
  rw [←e]
  exact (HeadTest.correct ((BareRun.formula k).small 0 1 2) (H:=B.H) (σ:=σ)
    ⟨rfl,fit⟩).trans ((BareRun.formula k).read _ _ _)

#print axioms numeric
#print axioms program_iff
end Scene
end
end GapStudy.Separation
