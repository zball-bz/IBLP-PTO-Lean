import KPLevels.ReadClock

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open GapStudy.ThreeSort
namespace Scene
variable (B : Scene V) [Nonempty U]

def prior (d r i g z : U) := Mem V z B.D ∧ B.BeforeData d r i g z

theorem prior_responds (d r : U) (v : Term Γ f0) (w : Term Γ f1) :
    Responds V Γ (fun x => B.prior d r (f0 x) (f1 x)) := by
  intro Y Δ π m z t
  exact (Def.mem t (.const _)).and (B.before_data d r v w π m z t)

def rowAt (ρ : ThreeSort.Env B.model) (i x : U) :=
  ThreeSort.cons (ThreeSort.cons (B.realsOf ρ) i) x

def query (d r : U) (ρ : ThreeSort.Env B.model) (p : Low) (i x g : U) :=
  B.eval (B.nums ρ) (B.rowAt ρ i x)
    (ThreeSort.cons (B.families ρ) (B.prior d r i g)) p

def kernel (d r : U) (ρ : ThreeSort.Env B.model) (p : Low) :
    Recursor V d r B.D where
  op := B.query d r ρ p
  test := by
    intro X Γ i x g h l k
    apply B.eval_def (n:=fun j _ => B.nums ρ j) (r:=fun j z => B.rowAt ρ (i z) (x z) j)
      (p:=fun j z => ThreeSort.cons (B.families ρ) (B.prior d r (i z) (g z)) j)
    · exact fun _ => .const _
    · intro j
      match j with
      | 0 => exact l
      | 1 => exact h
      | _+2 => exact .const _
    intro j
    cases j with
    | zero => exact B.prior_responds d r h k
    | succ j => exact constant_response V _ _
  past := by
    intro i x g h _ _ t
    have e : B.prior d r i g=B.prior d r i h := by
      unfold prior;rw [B.before_same d r t]
    unfold query;rw [e]

theorem current (ρ : ThreeSort.Env B.model) (p : Low) (i x : B.model.R) (G : B.model.F)
    (d r g : U) (e : ∀z, Mem V z G.val ↔ B.prior d r i.val g z) :
    (B.kernel d r ρ p).op i.val x.val g ↔ p.eval (RealClock.input ρ i x G) := by
  let η := RealClock.input ρ i x G
  have h : B.realsOf η=B.rowAt ρ i.val x.val := by
    funext j
    match j with
    | 0 | 1 | _+2 => rfl
  have u : B.families η=ThreeSort.cons (B.families ρ) (B.prior d r i.val g) := by
    funext j z
    cases j with
    | zero => exact propext (e z)
    | succ j => rfl
  have m := B.eval_iff p η
  rw [h,u] at m
  exact m

theorem table (I : B.model.F) (g : U) :
    ∃F : B.model.F, ∀z : B.model.R, B.model.upper z F ↔
      ∃ j : B.model.R, B.model.upper j I ∧
        ∃ x : B.model.R, B.ground.pair j x=z ∧ Graph.Entry V g j.val x.val := by
  let P := fun z => ∃j, Mem V j I.val ∧ ∃x, Mem V x B.D ∧ B.realPair j x z ∧ Graph.Entry V g j x
  obtain ⟨a,k⟩ := B.kp.separate B.D (P:=P) (by unfold P;kp_form)
  refine ⟨⟨a,fun _ e => ((k _).mp e).1⟩,fun z =>
    (k _).trans ((and_iff_right z.property).trans ?_)⟩
  constructor
  · rintro ⟨j,m,x,n,r,t⟩
    let J : B.model.R := ⟨j,I.property _ m⟩
    let X : B.model.R := ⟨x,n⟩
    exact ⟨J,m,X,(B.realPair_iff J X z).mp r,t⟩
  rintro ⟨j,m,x,h,e⟩
  exact ⟨j.val,m,x.val,x.property,(B.realPair_iff j x z).mpr h,e⟩

theorem prior_table (I E F : B.model.F) (i : B.model.R) (g : U) (p : B.Displays E r)
    (k : ∀z : B.model.R, B.model.upper z F ↔
      ∃ j : B.model.R, B.model.upper j I ∧
        ∃ x : B.model.R, B.ground.pair j x=z ∧ Graph.Entry V g j.val x.val) :
    ∃G : B.model.F, RealClock.Restricts B.ground I E F i G ∧
      ∀z, Mem V z G.val ↔ B.prior I.val r i.val g z := by
  obtain ⟨a,q⟩ := B.kp.separate B.D (P:=B.BeforeData I.val r i.val g)
    (by unfold BeforeData;kp_form)
  let G : B.model.F := ⟨a,fun _ t => ((q _).mp t).1⟩
  refine ⟨G,?_,q⟩
  intro z
  refine (q _).trans ((and_iff_right z.property).trans ?_)
  constructor
  · rintro ⟨j,m,t,x,n,b,v⟩
    let J : B.model.R := ⟨j,I.property _ m⟩
    let X : B.model.R := ⟨x,n⟩
    have e := (B.realPair_iff J X z).mp b
    exact ⟨(k _).mpr ⟨J,m,X,e,v⟩,J,m,(p J i).mp t,X,e⟩
  rintro ⟨m,j,t,v,x,e⟩
  obtain ⟨b,_,y,h,w⟩ := (k _).mp m
  obtain ⟨rfl,rfl⟩ := B.ground.pair_eq (e.trans h.symm)
  exact ⟨j.val,t,(p j i).mpr v,x.val,x.property,(B.realPair_iff j x z).mpr e,w⟩

#print axioms kernel
#print axioms prior_table
end Scene
end
end GapStudy.Separation
