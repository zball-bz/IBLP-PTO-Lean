import Carry.BareCore

/-! Ordinary Def at a successor in the cofinal chain, and capturing
the finitely many parameters of one external formula in one level. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Levels.History Parse
variable {n : ℕ}
namespace Chain
variable {S : Chain V n}

theorem Stage.succ (h : S.Stage q c d) (v : S.Stage i j a) (e : Check.Succ V q i) :
    Levels.Before V c j := by
  refine ⟨(Stage.compare h v ((e q).mpr (.inr rfl))).1,?_⟩
  intro w l
  obtain ⟨x,y,f,b⟩ := v.1.previous l
  rcases b with b|⟨rfl,mi⟩
  · exact .inl (f.lt h.1 (.inl b))
  rcases (e y).mp mi with eq|rfl
  · exact .inl (f.lt h.1 (.inr ⟨rfl,eq⟩))
  exact .inr (f.unique h.1)

theorem Level.next (l : S.Level d) :
    ∃ a, S.Level a ∧ ∃ v t, Truth.RowTest V d v t ∧ Levels.Def V (Truth.tests V) a d v t := by
  obtain ⟨q,c,h⟩ := l
  obtain ⟨i,m,e⟩ := old_succ S.head h.1.right
  obtain ⟨j,a,v⟩ := S.stage m
  have step := Stage.succ h v e
  refine ⟨a,⟨i,j,v⟩,?_⟩
  obtain ⟨_,D,rfl⟩ := h
  obtain ⟨_,E,rfl⟩ := v
  rw [E.overlap D step.1,E.end_eq]
  obtain ⟨r,s,t⟩ := E.F.rows _ (.inl step.1)
  have test := (E.F.run.2.2.2.1 _ _ _ _ t).2.2.1
  exact ⟨r,s,test,(E.equation (.inr rfl)).defn _ step _ _ test⟩

theorem Level.step (l : S.Level d) : ∃ a, S.Level a ∧ Step V d a := by
  obtain ⟨a,h,u,v,e,m⟩ := l.next
  exact ⟨a,h,Step.of_def S.head l.trans e m⟩

theorem Level.define (l : S.Level d) {φ : Formula} (m : Matrix false φ)
    (σ : ℕ → Inside V d) :
    ∃ g, S.inside g ∧ ∀ z, Mem V z g ↔
      ∃ x : Inside V d, x.val=z ∧ EdgeCode.Sat (inner V d) φ (update σ 0 x) := by
  obtain ⟨a,h,u,v,e,p⟩ := l.next
  obtain ⟨g,b,q⟩ := define_all S.head e p m σ
  exact ⟨g,⟨a,h,b⟩,q⟩

theorem Level.both (l : S.Level d) (v : S.Level a) :
    ∃ b, S.Level b ∧ PacketTower.Below V d b ∧ PacketTower.Below V a b := by
  rcases l.inclusion v with u|u
  · exact ⟨a,v,u,fun _ x => x⟩
  exact ⟨d,l,fun _ x => x,u⟩

theorem together (x y : S.Obj) : ∃ a, S.Level a ∧ Mem V x.val a ∧ Mem V y.val a := by
  obtain ⟨d,l,b⟩ := x.property
  obtain ⟨a,h,c⟩ := y.property
  obtain ⟨s,t,u,v⟩ := l.both h
  exact ⟨s,t,u _ b,v _ c⟩

theorem finite (σ : ℕ → S.Obj) (r : ℕ) :
    ∃ d, S.Level d ∧ ∀ i<r, Mem V (σ i).val d := by
  induction r with
  | zero =>
    obtain ⟨d,h,_⟩ := (σ 0).property
    exact ⟨d,h,fun i k => (Nat.not_lt_zero i k).elim⟩
  | succ r ih =>
    obtain ⟨d,h,m⟩ := ih
    obtain ⟨a,l,b⟩ := (σ r).property
    obtain ⟨s,t,u,v⟩ := h.both l
    refine ⟨_,t,fun i q => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp q with p|rfl
    · exact u _ (m _ p)
    exact v _ b

def Level.incl (h : S.Level d) : Inside V d ↪ S.Obj :=
  ⟨fun x => ⟨x.val,⟨d,h,x.property⟩⟩,fun _ _ l => Subtype.ext (congrArg (fun a : S.Obj => a.val) l)⟩

theorem Level.child (h : S.Level d) (x : Inside V d) (y : S.Obj)
    (m : Mem S.rel y (h.incl x)) : ∃ z, h.incl z=y :=
  ⟨⟨_,h.trans _ x.property _ m⟩,rfl⟩

theorem Level.read (h : S.Level d) {φ : Formula} (m : Matrix true φ)
    (τ : ℕ → Inside V d) (σ : ℕ → S.Obj)
    (a : ∀ i, φ.free false i → (τ i).val=(σ i).val)
    (ζ : ℕ → S.Obj → Prop) :
    EdgeCode.Sat (inner V d) φ τ ↔ φ.Real S.rel (fun _ => True) σ ζ := by
  have e : EdgeCode.Sat (inner V d) φ τ ↔
      φ.Real S.rel (fun _ => True) (h.incl ∘ τ) ζ :=
    m.absolute h.incl (fun _ _ => Iff.rfl) h.child (fun _ => rfl)
  exact e.trans ((Ren.identity φ).transfer (fun i b => Subtype.ext (a i b)) (fun _ _ => rfl))

end Chain
#print axioms Chain.Level.read
end OmegaY.PTO.Gap.Thin.Bare.Reglue
