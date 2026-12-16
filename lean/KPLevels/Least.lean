import KPLevels.Generate

/-! A reflexive comparison table records its domain on the
diagonal. It suffices to preserve antisymmetry and a simultaneous
minimum on every internal subset. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Present (V : Relation U) (c s x : U) := Mem V x c ∧ Graph.Entry V s x x

def Rigid (V : Relation U) (c s : U) :=
  ∀ x, Mem V x c → ∀ y, Mem V y c → Graph.Entry V s x y → Graph.Entry V s y x → x=y

def Leads (V : Relation U) (c s b : U) :=
  (∃ x, Mem V x c ∧ Graph.Entry V s x x ∧ Mem V x b) →
    ∃ x, Mem V x c ∧ Graph.Entry V s x x ∧ Mem V x b ∧
      ∀ y, Mem V y c → Graph.Entry V s y y → Mem V y b → Graph.Entry V s x y

def Chooses (V : Relation U) (c s : U) := Rigid V c s ∧ ∀ b, Leads V c s b

theorem check_Present (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Present V (f0 z) (f1 z) (f2 z)) := by unfold Present;kp_form

theorem check_Rigid [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) :
    Def V Γ (fun z => Rigid V (f0 z) (f1 z)) := by unfold Rigid;kp_form

theorem check_Leads [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Leads V (f0 z) (f1 z) (f2 z)) := by unfold Leads;kp_form

theorem fo_chooses [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) :
    FO V Γ (fun z => Chooses V (f0 z) (f1 z)) := by
  unfold Chooses
  apply FO.both
  · exact .small (check_Rigid u v)
  apply foAll
  exact .small (check_Leads (u.fst id) (v.fst id) (.snd _ _))

theorem Chooses.minimal (d : Chooses V c s) (M : KP V) {P : U → Prop}
    (e : Def V {id} P) (l : ∃x, Present V c s x ∧ P x) :
    ∃ x, Present V c s x ∧ P x ∧ ∀ y, Present V c s y → P y → Graph.Entry V s x y := by
  obtain ⟨b,m⟩ := M.separate c e
  obtain ⟨x,⟨u,t⟩,q⟩ := l
  obtain ⟨a,k,h,j,v⟩ := d.2 b ⟨x,u,t,(m _).mpr ⟨u,q⟩⟩
  exact ⟨a,⟨k,h⟩,((m _).mp j).2,fun y g z => v _ g.1 g.2 ((m _).mpr ⟨g.1,z⟩)⟩

def InitialOrder (V : Relation U) (c s : U) := ∀ x y, Graph.Entry V s x y ↔
  Mem V x c ∧ Mem V y c ∧ Head.Ord V x ∧ Head.Ord V y ∧ Upto V y x

theorem KP.init_order (M : KP V) [Nonempty U] (c : U) : ∃ s, InitialOrder V c s :=
  M.relation c c (R:=fun x y => Head.Ord V x ∧ Head.Ord V y ∧ Upto V y x)
    (D1.bounded (by kp_form))

theorem InitialOrder.has (d : InitialOrder V c s) (m : Mem V x c) (o : Head.Ord V x) :
    Present V c s x := ⟨m,(d _ _).mpr ⟨m,m,o,o,.inr rfl⟩⟩

theorem InitialOrder.chooses (d : InitialOrder V c s) (M : KP V) [Nonempty U] :
    Chooses V c s := by
  constructor
  · intro x _ y _ p q
    rcases ((d _ _).mp p).2.2.2.2 with k|rfl
    · exact (((d _ _).mp q).2.2.2.2.resolve_left (M.asymmetric k)).symm
    rfl
  rintro b ⟨x,m,t,j⟩
  have f : Def V {id} (fun x => Mem V x c ∧ Graph.Entry V s x x ∧ Mem V x b) := by kp_form
  obtain ⟨u,⟨p,q,r⟩,h⟩ := M.minimal (.small f) ⟨x,m,t,j⟩
  have a := ((d _ _).mp q).2.2.1
  refine ⟨u,p,q,r,?_⟩
  intro y k e g
  have o := ((d _ _).mp e).2.2.1
  refine (d _ _).mpr ⟨p,k,a,o,?_⟩
  exact (M.compare a o).imp_right fun l => l.resolve_right (fun v => h _ v ⟨k,e,g⟩)

#print axioms InitialOrder.chooses
end
end GapStudy.Separation
