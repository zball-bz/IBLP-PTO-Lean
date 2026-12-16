import KPLevels.Inner
import OneYTruth.BareGap.Theory

/-! The relation symbols naming the head, its height and omega
are conservative decorations of the pure membership structure.
The head assumptions are derived before doing the decoration. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula

def nameHead (V : Relation U) (w a z : U) : Relation U
  | 1,x,_ => Mem V x w
  | 3,x,_ => x=z
  | 5,x,_ => x=a
  | 7,x,_ => x=w
  | 9,x,_ => Mem V x z
  | k,x,y => V k x y

theorem change_def {T : Relation U} (l : Mem V = Mem T) (p : Def V Γ P) : Def T Γ P := by
  obtain ⟨q,m,n,e,h⟩ := p
  exact ⟨q,m,n,e,fun z => (pure_same l.symm m (fun i => n i z) _ _ _ _).trans (h z)⟩

theorem change_fo {T : Relation U} (l : Mem V = Mem T) (p : FO V Γ P) : FO T Γ P := by
  induction p with
  | small m => exact .small (change_def l m)
  | neg _ h => exact .neg h
  | both _ _ h j => exact .both h j
  | some _ h => exact .some h

theorem change_basic {T : Relation U} (l : Mem V = Mem T) {p : Formula} (h : Basic true p)
    (m : Valid V (fun _ => True) p) : Valid T (fun _ => True) p := by
  intro σ ζ k
  have u := m σ ζ k
  have e : V 0=T 0 := l
  cases h with
  | sep q f =>
    apply (real_select f).mpr
    obtain ⟨y,g⟩ := (real_select f).mp u
    refine ⟨y,fun x => ?_⟩
    rw [← l]
    exact (g x).trans (and_congr Iff.rfl (pure_same l q _ _ _ _ _))
  | _ =>
    simp only [extensional,emptyAx,pairAx,unionAx,infinityAx,regAx,inductiveSet,real_imp,
      real_all,real_iffF,real_alt,bounded,bel,Real,e] at u ⊢
    exact u

theorem KP.retag (M : KP V) (w a z : U) : KP (nameHead V w a z) := by
  have l : Mem V=Mem (nameHead V w a z) := rfl
  refine ⟨fun _ p => change_basic l p (M.basic _ p),?_,?_⟩
  · exact fun h x => M.collection (change_def l.symm h) x
  exact fun h => M.induction (change_fo l.symm h)

theorem tag_constructible (l : Constructible Truth.checks V) (w a z : U) :
    Constructible Truth.checks (nameHead V w a z) := by
  intro x
  obtain ⟨i,g,b,k,e⟩ := covers_level l x
  let W := nameHead V w a z
  have r : Levels.History.Runs W i g b := k
  have h := (Levels.history_real (σ:=histEnv i g b) (D:=fun _ => True)
    (ζ:=fun _ _ => False) (Truth.checked W)).mpr r
  exact ⟨i,g,b,(Levels.history_iff (σ:=histEnv i g b) Truth.checks).mp h,e⟩

namespace KP
variable (M : KP V) [Nonempty U]
include M

theorem named_room (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (q : FirstUncountable V a w) (h : RealLevel V a z) : HeadRoom (nameHead V w a z) w z := by
  have e := M.head l n q h
  exact ⟨M.retag w a z,tag_constructible l w a z,n,e,((e.ord M n q _).mp (q.omega M n)).1⟩

theorem named_ground (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (q : FirstUncountable V a w) (h : RealLevel V a z) :
    ∃ G : Bare.Ground (nameHead V w a z), G.carrier=z ∧ G.height=a ∧ G.omega=w := by
  let W := nameHead V w a z
  have k := M.named_room l n q h
  have e := M.head l n q h
  let H : HeadData W := {
    base := k.kp.basic
    carrier := z
    height := a
    omega := w
    nameA := fun _ => Iff.rfl
    nameHeight := fun _ => Iff.rfl
    nameOmega := fun _ => Iff.rfl
    old := fun _ => Iff.rfl
    trans := k.tr
    least := n
    numbers := fun _ => Iff.rfl
    shared := k.omega
    ordinals := e.ord M n q
    model := k.model }
  have no : ¬∃f, Graph.Surj W f w a := by
    rintro ⟨f,v⟩
    exact q.2.1 (M.least_representative (M.omega_ord n) (g:=f) (a:=a) v)
  exact ⟨⟨H,k.ac_inside,k.hc_inside (fun _ => Iff.rfl),k.vl,no⟩,rfl,rfl,rfl⟩

#print axioms named_ground
end KP
end
end GapStudy.Separation
