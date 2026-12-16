/-
Some proof steps adapted from Gap/HistoryWindow in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareClosure

/-! Basic axioms on the last-block union. The separation proof moves
only the parameters actually read by the bounded formula. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Parse
variable {n : ℕ}

namespace Chain
variable (S : Chain V n)

def baseMap : S.Obj ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
def om : S.Obj := ⟨S.M.omega,S.old S.M.shared⟩
def cap : S.Obj := ⟨S.M.height,S.head_in.2⟩
def headSet : S.Obj := ⟨S.M.carrier,S.head_in.1⟩

theorem ind_obj (b : S.Obj) :
    Head.Inductive S.rel b ↔ Head.Inductive V b.val := by
  constructor
  · rintro ⟨⟨x,m,e⟩,s⟩
    refine ⟨⟨x.val,m,fun y l => e ⟨y,S.down x _ l⟩ l⟩,?_⟩
    intro x l
    let u : S.Obj := ⟨x,S.down b x l⟩
    obtain ⟨y,h,p⟩ := s u l
    refine ⟨y.val,h,fun z => ⟨?_,?_⟩⟩
    · intro k
      exact ((p ⟨z,S.down y _ k⟩).mp k).imp id (congrArg (fun u : S.Obj => u.val))
    rintro (k|rfl)
    · exact (p ⟨_,S.down u _ k⟩).mpr (.inl k)
    exact (p u).mpr (.inr rfl)
  rintro ⟨⟨x,m,e⟩,s⟩
  refine ⟨⟨⟨x,S.down b x m⟩,m,fun y => e y.val⟩,?_⟩
  intro x l
  obtain ⟨y,h,p⟩ := s x.val l
  exact ⟨⟨y,S.down b y h⟩,h,fun z => (p z.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩

theorem omega : Head.Omega S.rel S.om :=
  ⟨(S.ind_obj S.om).mpr S.M.least.1,
    fun b h x m => S.M.least.2 b.val ((S.ind_obj b).mp h) x.val m⟩

def passage : Passage S.rel V where
  e := S.baseMap
  mem _ _ := Iff.rfl
  down x y h := ⟨⟨y,S.down x y h⟩,rfl⟩
  finite _ :=
    ⟨fun l b h => S.M.least.2 b h _ (l S.om S.omega.1),
      fun l b h => l b.val ((S.ind_obj b).mp h)⟩

theorem ext (x y : S.Obj) (e : ∀ z, Mem S.rel z x ↔ Mem S.rel z y) : x=y := by
  apply Subtype.ext
  exact Check.ext S.head _ _ (fun z =>
    ⟨fun m => (e ⟨_,S.down x z m⟩).mp m,fun m => (e ⟨_,S.down y z m⟩).mpr m⟩)

theorem pairs (x y : S.Obj) : ∃ z, Graph.Double S.rel z x y := by
  obtain ⟨a,l,h,m⟩ := together x y
  obtain ⟨b,r,d⟩ := l.step
  obtain ⟨u,s,v⟩ := d.double h m
  exact ⟨⟨u,⟨b,r,s⟩⟩,fun w => (v w.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩

theorem union (x : S.Obj) : ∃ b, ∀ z, Mem S.rel z b ↔
    ∃ y, Mem S.rel y x ∧ Mem S.rel z y := by
  obtain ⟨d,k,m⟩ := x.property
  obtain ⟨a,h,t⟩ := k.step
  let q : Matrix false (Thin.bounded 9 8 (bel 0 9)) :=
    .bd 9 8 (by decide) (.mem _ _)
  obtain ⟨b,l,f⟩ := t.one ⟨x.val,m⟩ q
  refine ⟨⟨b,⟨a,h,l⟩⟩,fun z => (f z.val).trans ?_⟩
  simp (disch := decide) only [EdgeCode.Sat,Truth.singletonEnv,Thin.bounded,
    Real,bel,update_self,update_of_ne]
  constructor
  · rintro ⟨y,e,v,s,u⟩
    exact ⟨k.incl v,s,by change Mem V z.val v.val;rw [←e];exact u⟩
  rintro ⟨y,s,w⟩
  have a := k.trans _ m _ s
  exact ⟨⟨z.val,k.trans _ a _ w⟩,rfl,⟨y.val,a⟩,s,w⟩

theorem separate (σ : ℕ → S.Obj) (ζ : ℕ → S.Obj → Prop) {φ : Formula} (m : Matrix true φ) :
    ∃ y, ∀ x, Mem S.rel x y ↔ Mem S.rel x (σ 1) ∧
      φ.Real S.rel (fun _ => True) (update σ 0 x) ζ := by
  let ψ := (bel 0 1).and φ
  have w : Matrix true ψ := .both (.mem _ _) m
  let k := width ψ + 2
  obtain ⟨d,h,l⟩ := finite σ k
  let τ (i : ℕ) : Inside V d :=
    if r : i<k then ⟨(σ i).val,l i r⟩ else ⟨(σ 0).val,l 0 (by unfold k;omega)⟩
  obtain ⟨g,t,e⟩ := h.define (HeadBackground.weaken w) τ
  have lift (y : Inside V d) (x : S.Obj) (b : y.val=x.val) :
      EdgeCode.Sat (inner V d) ψ (update τ 0 y) ↔
      Mem S.rel x (σ 1) ∧ φ.Real S.rel (fun _ => True) (update σ 0 x) ζ := by
    rw [h.read w _ (update σ 0 x) _ ζ]
    · exact and_congr (by simp [bel,Real,Mem]) Iff.rfl
    intro i a
    by_cases r : i=0
    · simp [r,b]
    have v : i<k := lt_trans (BoundedDef.free_lt a) (by unfold k;omega)
    simp [τ,r,v]
  refine ⟨⟨g,t⟩,fun x => (e x.val).trans ?_⟩
  constructor
  · rintro ⟨y,b,r⟩
    exact (lift y x b).mp r
  intro p
  let y : Inside V d := ⟨x.val,h.trans _ (l 1 (by unfold k;omega)) _ p.1⟩
  exact ⟨y,rfl,(lift y x rfl).mpr p⟩

#print axioms separate
end Chain
end OmegaY.PTO.Gap.Thin.Bare.Reglue
