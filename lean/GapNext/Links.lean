import GapNext.Tables

/-! Internally finite tuples related pointwise. In an arbitrary model
a coordinate exists on one side exactly when it exists on the other. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K P R T W : U}


open Val.Bounded (GraphOn)
variable {R₁ R₂ R₃ : U → U → Prop}

def SmallRel (V : ℕ → U → U → Prop) (Γ : Set (X → U)) (R : X → U → U → Prop) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
    ∀ a b : Y → U, Term Δ a → Term Δ b → Def V Δ (fun y => R (π y) (a y) (b y))

def MatchAt (V : ℕ → U → U → Prop) (P : U) (R : U → U → Prop) (f g i : U) :=
  ∃ x, Mem V x P ∧ ∃ y, Mem V y P ∧ Graph.Entry V f i x ∧ Graph.Entry V g i y ∧ R x y

def Link (H : HeadData V) (P : U) (R : U → U → Prop) (f g : U) : Prop :=
  ∃ n, Mem V n H.omega ∧ GraphOn V P f n ∧ GraphOn V P g n ∧
      ∀ i, Mem V i n → MatchAt V P R f g i

theorem match_small {R' : X → U → U → Prop} {f' g' i' : X → U}
    (s : SmallRel V Γ R') (a : Term Γ f') (b : Term Γ g') (l : Term Γ i') :
    Def V Γ (fun x => MatchAt V P (R' x) (f' x) (g' x) (i' x)) := by
  refine some_in (.const P) ?_
  intro Y Δ π m x q
  refine some_in (.const P) ?_
  intro Z Θ ρ t y r
  let n := m.trans t
  exact (Def.entry (n.term a) (n.term l) (t.term q)).and
    ((Def.entry (n.term b) (n.term l) r).and (s _ n _ _ (t.term q) r))

theorem link_small {R' : X → U → U → Prop} {f' g' : X → U}
    (H : HeadData V) (P : U) (s : SmallRel V Γ R') (a : Term Γ f') (b : Term Γ g') :
    Def V Γ (fun x => Link H P (R' x) (f' x) (g' x)) := by
  refine some_in (.const H.omega) ?_
  intro Y Δ π m n l
  refine (graph_small (.const P) (m.term a) l).and ((graph_small (.const P) (m.term b) l).and ?_)
  refine all_in l ?_
  intro Z Θ ρ t y r
  let d := m.trans t
  exact match_small (R':=R' ∘ π ∘ ρ) (fun _ p => s _ (d.trans p)) (d.term a) (d.term b) r

theorem fn_mono (fn : Val.FunctionTo V a f) (l : PacketTower.Below V a b) :
    Val.FunctionTo V b f := by
  obtain ⟨k,m,d,r⟩ := fn
  exact ⟨k,m,d,fun i y h => l _ (r i y h)⟩

theorem graph_of_fn (fn : Val.FunctionTo V P f) (d : Graph.OnDomain V f n) :
    GraphOn V P f n := by
  obtain ⟨_,_,_,r⟩ := fn
  exact ⟨d,r⟩

theorem function_ext (H : HeadData V) (a : Graph.OnDomain V f n) (b : Graph.OnDomain V g n)
    (hit : ∀ i x y, Graph.Entry V f i x → Graph.Entry V g i y → x=y) : f=g := by
  apply Check.ext H
  intro z
  constructor
  · intro m
    obtain ⟨i,x,u,e⟩ := a.1 z m
    obtain ⟨y,⟨p,l,q⟩,_⟩ := b.2 i u
    obtain rfl := hit i x y ⟨z,m,e⟩ ⟨p,l,q⟩
    exact Val.Bounded.pair_unique H q e ▸ l
  intro m
  obtain ⟨i,y,u,e⟩ := b.1 z m
  obtain ⟨x,⟨p,l,q⟩,_⟩ := a.2 i u
  obtain rfl := hit i x y ⟨p,l,q⟩ ⟨z,m,e⟩
  exact Val.Bounded.pair_unique H q e ▸ l

namespace Link
variable (h : Link H P R₁ f g)
include h

theorem reverse : Link H P (fun x y => R₁ y x) g f := by
  obtain ⟨n,m,a,b,s⟩ := h
  refine ⟨n,m,b,a,?_⟩
  intro i l
  obtain ⟨x,u,y,v,p,q,t⟩ := s i l
  exact ⟨y,v,x,u,q,p,t⟩

theorem mono (t : ∀ x y, R₁ x y → R₂ x y) : Link H P R₂ f g := by
  obtain ⟨n,m,a,b,s⟩ := h
  refine ⟨n,m,a,b,?_⟩
  intro i l
  obtain ⟨x,u,y,v,p,q,r⟩ := s i l
  exact ⟨x,u,y,v,p,q,t x y r⟩

theorem eq_domain (d : Graph.OnDomain V f n) : Graph.OnDomain V g n := by
  obtain ⟨m,_,a,b,_⟩ := h
  exact Val.same_length H a.1 d ▸ b.1

theorem left (e : Graph.Entry V f i x) : ∃ y, Graph.Entry V g i y ∧ R₁ x y := by
  obtain ⟨n,m,a,_,s⟩ := h
  obtain ⟨u,_,y,_,p,q,t⟩ := s i (a.1.domain e)
  exact ⟨y,q,a.1.single p e ▸ t⟩

theorem right (e : Graph.Entry V g i y) : ∃ x, Graph.Entry V f i x ∧ R₁ x y :=
  h.reverse.left e

theorem match_entry (e : Graph.Entry V f i x) (l : Graph.Entry V g i y) : R₁ x y := by
  obtain ⟨_,a,t⟩ := h.left e
  obtain ⟨_,_,_,b,_⟩ := h
  exact b.1.single a l ▸ t

theorem equal (other : Link H P R₂ f v)
    (agree : ∀ i z x y, Graph.Entry V f i z → R₁ z x → R₂ z y → x=y) : g=v := by
  obtain ⟨n,_,a,_⟩ := (show Link H P R₁ f g from h)
  have u := h.eq_domain a.1
  apply function_ext H u (other.eq_domain a.1)
  intro i x y e t
  obtain ⟨z,l,_⟩ := a.1.2 i (u.domain e)
  exact agree _ _ _ _ l (h.match_entry l e) (other.match_entry l t)

theorem join (other : Link H P R₂ f v)
    (merge : ∀ z x y, R₁ z x → R₂ z y → R₃ x y) : Link H P R₃ g v := by
  obtain ⟨n,m,a,b,s⟩ := (show Link H P R₁ f g from h)
  obtain ⟨k,_,j,c,_⟩ := (show Link H P R₂ f v from other)
  obtain rfl := Val.same_length H a.1 j.1
  refine ⟨n,m,b,c,?_⟩
  intro i l
  obtain ⟨z,_,x,hx,d,e,t⟩ := s _ l
  obtain ⟨y,w,_⟩ := other.left d
  exact ⟨x,hx,y,c.2 _ _ w,e,w,merge z x y t (other.match_entry d w)⟩

theorem add (u : Val.Append V f x v) (s : Val.Append V g y w)
    (b : Mem V x P) (c : Mem V y P) (r : R₁ x y) : Link H P R₁ v w := by
  obtain ⟨n,hn,a,d,e⟩ := h
  have fin : Val.Finite V n := fun _ l => H.least.2 _ l _ hn
  obtain ⟨i,p,j,k⟩ := append_to H (x:=P) ⟨n,fin,a⟩ b u
  obtain ⟨m,_,l,t⟩ := append_to H (x:=P) ⟨n,fin,d⟩ c s
  have ni := u.length H a.1 j
  have nm := s.length H d.1 l
  obtain rfl := Check.ext H i m (fun z => (ni z).trans (nm z).symm)
  refine ⟨i,p _ H.least.1,⟨j,k⟩,⟨l,t⟩,?_⟩
  intro z mz
  rcases (ni _).mp mz with v'|rfl
  · obtain ⟨p,b,q,c,r,t,h⟩ := e z v'
    exact ⟨p,b,q,c,(u.entry H a.1).mpr (.inl r),(s.entry H d.1).mpr (.inl t),h⟩
  exact ⟨x,b,y,c,(u.entry H a.1).mpr (.inr ⟨rfl,rfl⟩),
    (s.entry H d.1).mpr (.inr ⟨rfl,rfl⟩),r⟩

end Link
#print axioms link_small
#print axioms Link.add
#print axioms Link.equal
#print axioms Link.join
end GapStudy.GapNext

