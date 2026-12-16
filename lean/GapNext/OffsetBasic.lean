import GapNext.OffsetArguments

/-! Bounded separation and basic set operations on a restricted carrier. The proof adapts Carry/BareBasic and WO-PTO-Lean b4dc246, Apache-2.0. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}

namespace Region
variable (C : Region V d₀)
open Parse Truth
def baseMap : C.Obj ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
def om : C.Obj := ⟨C.M.omega,C.old C.M.shared⟩
def cap : C.Obj := ⟨C.M.height,C.head_in.2⟩
def headSet : C.Obj := ⟨C.M.carrier,C.head_in.1⟩

theorem ind_obj (b : C.Obj) :
    Head.Inductive C.rel b ↔ Head.Inductive V b.val := by
  constructor
  · rintro ⟨⟨x,m,e⟩,s⟩
    refine ⟨⟨x.val,m,fun y l => e ⟨y,C.down x _ l⟩ l⟩,?_⟩
    intro x l
    let u : C.Obj := ⟨x,C.down b x l⟩
    obtain ⟨y,h,p⟩ := s u l
    refine ⟨y.val,h,fun z => ⟨?_,?_⟩⟩
    · intro k
      exact ((p ⟨z,C.down y _ k⟩).mp k).imp id (congrArg (fun u : C.Obj => u.val))
    rintro (k|rfl)
    · exact (p ⟨_,C.down u _ k⟩).mpr (.inl k)
    exact (p u).mpr (.inr rfl)
  rintro ⟨⟨x,m,e⟩,s⟩
  refine ⟨⟨⟨x,C.down b x m⟩,m,fun y => e y.val⟩,?_⟩
  intro x l
  obtain ⟨y,h,p⟩ := s x.val l
  exact ⟨⟨y,C.down b y h⟩,h,fun z => (p z.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩

theorem omega : Head.Omega C.rel C.om :=
  ⟨(C.ind_obj C.om).mpr C.M.least.1,
    fun b h x m => C.M.least.2 b.val ((C.ind_obj b).mp h) x.val m⟩

def passage : Passage C.rel V where
  e := C.baseMap
  mem _ _ := Iff.rfl
  down x y h := ⟨⟨y,C.down x y h⟩,rfl⟩
  finite _ :=
    ⟨fun l b h => C.M.least.2 b h _ (l C.om C.omega.1),
      fun l b h => l b.val ((C.ind_obj b).mp h)⟩

theorem ext (x y : C.Obj) (e : ∀ z, Mem C.rel z x ↔ Mem C.rel z y) : x=y := by
  apply Subtype.ext
  exact Check.ext C.head _ _ (fun z =>
    ⟨fun m => (e ⟨_,C.down x z m⟩).mp m,fun m => (e ⟨_,C.down y z m⟩).mpr m⟩)

theorem pairs (x y : C.Obj) : ∃ z, Graph.Double C.rel z x y := by
  obtain ⟨a,l,h,m⟩ := C.together x y
  obtain ⟨b,r,d⟩ := l.step
  obtain ⟨u,s,v⟩ := d.double h m
  exact ⟨⟨u,C.trans _ r.at_top _ s⟩,fun w => (v w.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩

theorem union (x : C.Obj) : ∃ b, ∀ z, Mem C.rel z b ↔
    ∃ y, Mem C.rel y x ∧ Mem C.rel z y := by
  obtain ⟨d,k,m⟩ := C.member x
  obtain ⟨a,h,t⟩ := k.step
  let q : Matrix false (Thin.bounded 9 8 (bel 0 9)) :=
    .bd 9 8 (by decide) (.mem _ _)
  obtain ⟨b,l,f⟩ := t.one ⟨x.val,m⟩ q
  refine ⟨⟨b,C.trans _ h.at_top _ l⟩,fun z => (f z.val).trans ?_⟩
  simp (disch := decide) only [EdgeCode.Sat,Truth.singletonEnv,Thin.bounded,
    Real,bel,update_self,update_of_ne]
  constructor
  · rintro ⟨y,e,v,s,u⟩
    exact ⟨k.incl v,s,by change Mem V z.val v.val;rw [←e];exact u⟩
  rintro ⟨y,s,w⟩
  have a := k.trans _ m _ s
  exact ⟨⟨z.val,k.trans _ a _ w⟩,rfl,⟨y.val,a⟩,s,w⟩

theorem separate (σ : ℕ → C.Obj) (ζ : ℕ → C.Obj → Prop) {φ : Formula} (m : Matrix true φ) :
    ∃ y, ∀ x, Mem C.rel x y ↔ Mem C.rel x (σ 1) ∧
      φ.Real C.rel (fun _ => True) (update σ 0 x) ζ := by
  let ψ := (bel 0 1).and φ
  have w : Matrix true ψ := .both (.mem _ _) m
  let k := width ψ + 2
  obtain ⟨d,h,l⟩ := C.finite σ k
  let τ (i : ℕ) : Inside V d :=
    if r : i<k then ⟨(σ i).val,l i r⟩ else ⟨(σ 0).val,l 0 (by unfold k;omega)⟩
  obtain ⟨g,t,e⟩ := h.define (HeadBackground.weaken w) τ
  have lift (y : Inside V d) (x : C.Obj) (b : y.val=x.val) :
      EdgeCode.Sat (inner V d) ψ (update τ 0 y) ↔
      Mem C.rel x (σ 1) ∧ φ.Real C.rel (fun _ => True) (update σ 0 x) ζ := by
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
end Region
end GapStudy.GapNext.Offset
