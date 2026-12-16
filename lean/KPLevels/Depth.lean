import KPLevels.Table

/-! A set of reflexive comparison tables and their graph indexed
by the internal natural numbers. The invariant is verified by
set-theoretic induction even for nonstandard indices. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Located (V : Relation U) (a h n s : U) := Mem V s a ∧ Graph.Entry V h n s

theorem check_Located (a0 : Term Γ f0) (a1 : Term Γ f1) (a2 : Term Γ f2) (a3 : Term Γ f3) :
    Def V Γ (fun z => Located V (f0 z) (f1 z) (f2 z) (f3 z)) := by unfold Located;kp_form

structure Depth (R : Resource V c g) where
  square : U
  sq : Square V c square
  all : U
  h : U
  covers : ∀ s, Mem V s all → ∃ n, Mem V n R.H.omega ∧ Located V all h n s
  total : ∀ n, Mem V n R.H.omega → ∃ s, Located V all h n s
  unique : ∀ ⦃n s t⦄, Mem V n R.H.omega → Located V all h n s → Located V all h n t → s=t
  first : ∀ ⦃n s⦄, Zero V n → Located V all h n s → InitialOrder V c s
  next : ∀ ⦃n m s t⦄, Mem V n R.H.omega → Check.Succ V n m →
    Located V all h n s → Located V all h m t → TableStep V c g square s t

namespace Resource
variable (R : Resource V c g) [Nonempty U]

theorem depth : Nonempty (Depth R) := by
  let M := R.H.kp
  obtain ⟨s,d⟩ := M.init_order c
  obtain ⟨b,sq⟩ := M.product c c
  let P : Process V := {
    ok := fun x => x=x
    start := fun x => x=s
    next := TableStep V c g b
    initial := ⟨_,rfl,rfl⟩
    first := fun _ _ _ p _ q => p.trans q.symm
    moves := fun x _ => let ⟨y,q⟩ := TableStep.make M c g b x; ⟨y,rfl,q⟩
    unique := fun _ _ _ _ _ p _ q => TableStep.single M p q
    root := E1.bounded (Def.eq ident (.const _))
    rule := E1.bounded (check_TableStep (.const _) (.const _) (.const _) (ident.fst _) (.snd _ _))
    check := A1.bounded (Def.eq ident ident) }
  have e := P.positive M (E1.bounded (Def.eq ident ident)) R.H.omega
  have t := P.total M R.H.least
  have u := P.single M R.H.least
  obtain ⟨a,l⟩ := M.image e t u
  obtain ⟨h,p⟩ := M.graph e t u
  have loc (n x) (m : Mem V n R.H.omega) (r : P.Value R.H.omega n x) : Located V a h n x :=
    ⟨(l x).mpr ⟨n,m,r⟩,(p n x).mpr ⟨m,r⟩⟩
  refine ⟨b,sq,a,h,?_,?_,?_,?_,?_⟩
  · intro v r
    obtain ⟨n,m,q⟩ := (l v).mp r
    exact ⟨n,m,loc _ _ m q⟩
  · intro n m
    obtain ⟨x,r⟩ := t n m
    exact ⟨x,loc n x m r⟩
  · intro n x y m f j
    exact u m ((p _ _).mp f.2).2 ((p _ _).mp j.2).2
  · intro n x k f
    obtain ⟨m,v⟩ := (p _ _).mp f.2
    have e : x=s := v.first m k
    exact e.symm ▸ d
  intro n m x y i j f v
  exact ((p _ _).mp f.2).2.step M R.H.least i j ((p _ _).mp v.2).2

end Resource

namespace Depth
variable {R : Resource V c g} (D : Depth R) [Nonempty U]
include D

theorem induction {P : U → Prop} (d : FO V {id} P)
    (from_ord : ∀ s, InitialOrder V c s → P s)
    (forward : ∀ s t, TableStep V c g D.square s t → P s → P t) :
    ∀ s, Mem V s D.all → P s := by
  have e : FO V {id} (fun n => ∀ s, Located V D.all D.h n s → P s) := by
    apply foAll
    apply FO.imp
    · apply FO.small;kp_form
    exact d.comp (one_map (.snd _ _))
  have q := R.H.kp.nat_induct R.H.least e (fun _ v _ f => from_ord _ (D.first v f))
    (fun n m ih y h t r => by
      obtain ⟨s,a⟩ := D.total n m
      exact forward _ _ (D.next m h a r) (ih s a))
  intro s i
  obtain ⟨n,k,l⟩ := D.covers _ i
  exact q _ k _ l

def Ready (V : Relation U) (c s : U) :=
  Chooses V c s ∧ ∀ x, Mem V x c → Head.Ord V x → Present V c s x

theorem ready (l : Mem V s D.all) : Ready V c s := by
  have a : FO V {id} (Ready V c) := by
    unfold Ready
    exact (fo_chooses (.const _) ident).both (.small (by kp_form))
  refine D.induction a (fun _ h => ⟨h.chooses R.H.kp,fun _ => h.has⟩) ?_ s l
  intro s t n j
  refine ⟨n.lift R.H.kp D.sq R j.1,fun x m o => ?_⟩
  obtain ⟨z,u,v⟩ := R.H.least.1.1
  have w := j.2 z (R.safe.1 _ R.omega _ u) (Natural.zero v).1
  have y := j.2 _ m o
  exact n.produces R.H.kp D.sq j.1 (r:=z) (x:=x) (y:=x) ⟨w,y,y,m,.inl ⟨v,rfl⟩⟩

#print axioms Resource.depth
#print axioms ready
end Depth
end
end GapStudy.Separation
