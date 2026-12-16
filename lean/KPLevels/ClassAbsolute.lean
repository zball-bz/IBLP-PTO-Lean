import KPLevels.InnerKP

/-! Absolute parsing and history verification between the ambient
KP model and its inner constructible class. The inner KP model can
itself supply a transitive hull large enough for a syntax witness. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse
namespace Core
variable (H : Core V) [Nonempty U]

def class_passage : Passage (inL V) V where
  e := lmap V
  mem _ _ := Iff.rfl
  down := H.down_map
  finite n := by
    constructor
    · intro k b b0
      exact H.least.2 _ b0 _ (k _ H.same_numbers.1)
    exact fun k b b0 => k _ ((H.class_inductive b).mp b0)

include H

theorem safe_up {c : Obj V} (h : SafeHull (inL V) c) : SafeHull V c.val := by
  refine ⟨(H.transitive c).mp h.1,?_,?_⟩
  · intro x m
    let X : Obj V := ⟨x,c.property.down H.kp m⟩
    obtain ⟨u,t,v⟩ := h.2.1 X m
    refine ⟨u.val,t,?_,?_⟩
    · intro y n z k
      let Y : Obj V := ⟨y,X.property.down H.kp n⟩
      exact v.1 Y n ⟨z,Y.property.down H.kp k⟩ k
    intro z k
    obtain ⟨y,r,s⟩ := v.2 ⟨z,u.property.down H.kp k⟩ k
    exact ⟨y.val,r,s⟩
  intro x m y n
  let X : Obj V := ⟨x,c.property.down H.kp m⟩
  let Y : Obj V := ⟨y,c.property.down H.kp n⟩
  obtain ⟨u,t,v⟩ := h.2.2 X m Y n
  refine ⟨u.val,t,fun z => ?_⟩
  constructor
  · intro k
    exact ((v ⟨z,u.property.down H.kp k⟩).mp k).imp
      (congrArg Subtype.val) (congrArg Subtype.val)
  rintro (rfl|rfl)
  · exact (v X).mpr (.inl rfl)
  exact (v Y).mpr (.inr rfl)

theorem read_class (p : Well V f n) :
    ∃x y : Obj V, x.val=f ∧ y.val=n ∧ Well (inL V) x y := by
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  obtain ⟨c,s,w,_,_,_⟩ := H.innerCore.ready H.natural H.natural H.natural
  have h := H.safe_up s
  have wc : Mem V H.omega c.val := w
  let B : Passage (inner V c.val) (inL V) := {
    e := ⟨fun x => ⟨x.val,c.property.down H.kp x.property⟩,
      fun _ _ k => Subtype.ext (congrArg (fun t : Obj V => t.val) k)⟩
    mem _ _ := Iff.rfl
    down := fun x y e => ⟨⟨y.val,h.1 _ x.property _ e⟩,Subtype.ext rfl⟩
    finite := fun u => ((H.passage h.1 wc).finite _).trans
      (H.class_passage.finite ⟨u.val,c.property.down H.kp u.property⟩).symm }
  obtain ⟨x,y,j,k,m⟩ := H.syntax_closed h.1 wc h p
  exact ⟨_,_,j,k,B.well_up m⟩

def class_window : Window (inL V) V where
  toPassage := H.class_passage
  read := H.read_class
  nums := fun m => ⟨⟨_,H.natural.property.down H.kp (m _ H.least.1)⟩,rfl⟩

theorem class_history (i g a : Obj V) :
    Levels.History.Runs (inL V) i g a ↔ Levels.History.Runs V i.val g.val a.val :=
  H.class_window.kp_history_absolute H _ _ _

theorem class_level (i a : Obj V) : RealLevel (inL V) i a ↔ RealLevel V i.val a.val := by
  constructor
  · rintro ⟨g,k⟩
    exact ⟨_,(H.class_history _ _ _).mp k⟩
  rintro ⟨g,k⟩
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  obtain ⟨x,t,r⟩ := H.innerCore.layers i ((H.same_ord i).mpr k.1)
  have e : x.val=a.val := (Levels.History.kp_unique H ((H.class_history i t x).mp r) k).2
  exact ⟨t,(Subtype.ext e : x=a) ▸ r⟩

theorem class_vl : Constructible Truth.checks (inL V) := by
  intro x
  obtain ⟨i,a,e,m⟩ := x.property
  let I : Obj V := ⟨i,H.kp.inL_ord e.ord⟩
  let A : Obj V := ⟨a,e.isL H.kp⟩
  obtain ⟨g,k⟩ := (H.class_level I A).mpr e
  have r := (Levels.history_real (σ:=histEnv I g A) (D:=fun _ => True)
    (ζ:=fun _ _ => False) (Truth.checked _)).mpr k
  exact ⟨I,g,A,(Levels.history_iff (σ:=histEnv I g A) Truth.checks).mp r,m⟩

#print axioms class_history
#print axioms class_vl
end Core
end
end GapStudy.Separation
