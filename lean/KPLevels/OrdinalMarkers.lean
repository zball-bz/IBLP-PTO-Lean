import KPLevels.CarryWO

/-! An explicit pure definition of countability inside L. The
ambient first uncountable is required by K, and may exceed the
ordinal named for the WO translation. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula

def LSmall (V : Relation U) (a w : U) :=
  Zero V a ∨ ∃g, InL V g ∧ Graph.Surj V g w a

def FirstL (V : Relation U) (a w : U) :=
  Head.Ord V a ∧ ¬LSmall V a w ∧ ∀i, Mem V i a → LSmall V i w

namespace Core
variable (H : Core V) [Nonempty U]
include H

theorem zero_abs (x : Obj V) : Zero (inL V) x ↔ Zero V x.val :=
  ⟨fun p _ m => p ⟨_,x.property.down H.kp m⟩ m,fun p y => p y.val⟩

theorem onto_abs (f a : Obj V) : Graph.Onto (inL V) f a ↔ Graph.Onto V f.val a.val := by
  let B := H.class_passage
  constructor
  · intro t y
    constructor
    · intro m
      let Y : Obj V := ⟨y,a.property.down H.kp m⟩
      obtain ⟨x,u⟩ := (t Y).mp m
      exact ⟨x.val,(B.entry f x Y).mp u⟩
    rintro ⟨x,p,m,q⟩
    let P : Obj V := ⟨p,f.property.down H.kp m⟩
    obtain ⟨⟨x',e⟩,y',r⟩ := B.coords (z:=P) q
    obtain rfl := e
    obtain rfl := r
    exact (t y').mpr ⟨x',(B.entry f _ _).mpr ⟨_,m,q⟩⟩
  intro t y
  constructor
  · intro m
    obtain ⟨x,p,n,q⟩ := (t y.val).mp m
    let P : Obj V := ⟨p,f.property.down H.kp n⟩
    obtain ⟨⟨x',e⟩,_⟩ := B.coords (z:=P) q
    obtain rfl := e
    exact ⟨x',(B.entry f _ _).mpr ⟨_,n,q⟩⟩
  rintro ⟨x,p⟩
  exact (t _).mpr ⟨x.val,(B.entry f x y).mp p⟩

theorem small_abs (a : Obj V) : Small (inL V) a H.natural ↔ LSmall V a.val H.omega := by
  apply or_congr (H.zero_abs a)
  have g (f : Obj V) : Graph.Surj (inL V) f H.natural a ↔ Graph.Surj V f.val H.omega a.val :=
    and_congr (H.class_passage.onDomain _ _) (H.onto_abs f a)
  exact ⟨fun ⟨f,m⟩ => ⟨f.val,f.property,(g _).mp m⟩,fun ⟨f,k,m⟩ => ⟨⟨f,k⟩,(g _).mpr m⟩⟩

theorem first_abs (a : Obj V) :
    FirstUncountable (inL V) a H.natural ↔ FirstL V a.val H.omega := by
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  rw [←H.class_kp.w1_iff H.same_numbers]
  refine and_congr (H.same_ord a) (and_congr (not_congr (H.small_abs a)) ?_)
  constructor
  · intro p i m
    let I : Obj V := ⟨i,a.property.down H.kp m⟩
    exact (H.small_abs I).mp (p I m)
  exact fun p i k => (H.small_abs _).mpr (p i.val k)

#print axioms first_abs
end Core

namespace Schema
variable {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}

def constructible6 : Formula := .ex 0 (.ex 1 (.ex 2 (.and (Levels.history Truth.checks) (bel 6 2))))
def lCountable (j : ℕ) : Formula := alt (Index.zero j) (.ex 6 (.and constructible6 (surj 6 3 j)))
def lInitial : Formula :=
  .and (Index.ordinal 0) (.and (.neg (lCountable 0)) (.all 4 (.imp (bel 4 0) (lCountable 4))))
def lMarker : Formula := .ex 0 (.ex 1 (.ex 2 (.ex 3
  (.and assign (.and natural (.and lInitial (Levels.history Truth.checks)))))))

theorem constructible6_real : constructible6.Real V D σ ζ ↔ InL V (σ 6) := by
  simp (disch:=decide) only [constructible6,Real,Levels.history_real (Truth.checked V),
    update_self,update_of_ne,bel]
  exact ⟨fun ⟨i,g,b,t,u⟩ => ⟨i,b,⟨g,t⟩,u⟩,fun ⟨i,b,⟨g,t⟩,u⟩ => ⟨i,g,b,t,u⟩⟩

theorem lCountable_real {j : ℕ} (e : j≠6) :
    (lCountable j).Real V D σ ζ ↔ LSmall V (σ j) (σ 3) := by
  simp (disch:=first | exact e | decide) only [lCountable,LSmall,real_alt,Index.zero_real,
    Real,constructible6_real,surj_real,update_self,update_of_ne]
  rfl

theorem lInitial_real : lInitial.Real V D σ ζ ↔ FirstL V (σ 0) (σ 3) := by
  simp (disch:=decide) only [lInitial,FirstL,Index.ordinal_real,lCountable_real,
    Real,real_all,real_imp,bel,Mem,update_self,update_of_ne]

theorem lMarker_real : lMarker.Real V D σ ζ ↔
    ∃ a g z w, Tagged V w a z ∧ Head.Omega V w ∧ FirstL V a w ∧ Levels.History.Runs V a g z := by
  simp (disch:=decide) only [lMarker,Real,assign_real,natural_real,lInitial_real,
    Levels.history_real (Truth.checked V),update_self,update_of_ne,Levels.History.Runs]

theorem lMarker_first : lMarker.firstOrder := by
  have f (j) : (lCountable j).firstOrder := by
    simp [lCountable,constructible6,Index.zero,alt,firstOrder,bel,Formula.all,surj_first,
      Levels.history_first]
  simp [lMarker,assign,natural,lInitial,inductiveSet,bounded,iffF,alt,firstOrder,Formula.all,
    Formula.imp,bel,Index.ordinal_first,f,Levels.history_first]

#print axioms lMarker_real
end Schema
end
end GapStudy.Separation
