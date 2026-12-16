import KPLevels.RealOrder

/-! Hereditarily countable sets are those belonging to a
transitive set which carries an injection into omega. The
certificate predicate can be bounded by a single pack. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Hered (V : Relation U) (w x : U) :=
  ∃ t f, Head.Trans V t ∧ Mem V x t ∧ Injection V t w f

def HCert (V : Relation U) (w x u : U) :=
  ∃t, Mem V t u ∧ ∃f, Mem V f u ∧ Head.Trans V t ∧ Mem V x t ∧ Fits V t w f

theorem check_HCert [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => HCert V (f0 z) (f1 z) (f2 z)) := by unfold HCert;kp_form

theorem Fits.clean (q : Fits V t w f) (M : KP V) [Nonempty U] :
    ∃g, Injection V t w g := by
  obtain ⟨g,_,e⟩ := M.clean t w f
  refine ⟨g,?_,?_,?_⟩
  · intro x m
    obtain ⟨j,n,h⟩ := q.1 _ m
    exact ⟨j,n,(e _ _).mpr ⟨m,n,h⟩⟩
  · intro x m i j p r
    obtain ⟨_,u,v⟩ := (e _ _).mp p
    obtain ⟨_,w,k⟩ := (e _ _).mp r
    exact q.2.1 _ m _ u _ w v k
  intro x y i p r
  obtain ⟨m,n,o⟩ := (e _ _).mp p
  obtain ⟨h,_,k⟩ := (e _ _).mp r
  exact q.2.2 _ n _ m _ h o k

theorem KP.hered_iff (M : KP V) [Nonempty U] :
    Hered V w x ↔ ∃u, HCert V w x u := by
  constructor
  · rintro ⟨t,f,s,h,k⟩
    obtain ⟨u,v⟩ := M.facts.double t f
    exact ⟨u,t,(v _).mpr (.inl rfl),f,(v _).mpr (.inr rfl),s,h,k.fits⟩
  rintro ⟨u,t,_,f,_,s,h,k⟩
  obtain ⟨g,e⟩ := k.clean M
  exact ⟨t,g,s,h,e⟩

theorem Hered.down (h : Hered V w x) (m : Mem V y x) : Hered V w y := by
  obtain ⟨t,f,s,k,e⟩ := h
  exact ⟨t,f,s,s _ k _ m,e⟩

theorem Hered.counted (h : Hered V w x) : ∃f, Injection V x w f := by
  obtain ⟨t,f,s,k,e⟩ := h
  exact ⟨f,e.restrict (s _ k)⟩

theorem Collapse.elements (K : Collapse V d b f) (M : KP V) [Nonempty U]
    (u : Head.Trans V t) (l : Sub V t d) :
    ∀ x, Mem V x t → Graph.Entry V f x x := by
  have e : Def V {id} (fun x => Mem V x t → Graph.Entry V f x x) := by kp_form
  refine M.induction (.small e) ?_
  intro x ih m
  obtain ⟨z,p⟩ := (K.domain _).mp (l _ m)
  have k : x=z := by
    apply M.facts.ext
    intro y
    constructor
    · intro n
      exact K.push (ih _ n (u _ m _ n)) p n
    intro n
    obtain ⟨s,_,v,r⟩ := (K.shows p).2 _ n
    exact K.single (ih _ v (u _ m _ v)) r ▸ v
  rwa [← k] at p

def Request.range (V : Relation U) (t f : U) : Request V :=
  ⟨fun x _ y => Mem V y t ∧ Graph.Entry V f y x,
    fun u _ v => (Def.mem v (.const _)).and (Def.entry (.const _) v u)⟩

theorem Request.range_sub (m : CoversRequest V c d (range V t f)) (k : Sub V t c)
    (n : Sub V w d) (q : Injection V t w f) : Sub V t d := by
  intro x e
  obtain ⟨i,l,r⟩ := q.1 _ e
  obtain ⟨y,s,p⟩ := m _ (n _ l) _ (n _ l) ⟨_,k _ e,e,r⟩
  have a : Mem V y t ∧ Graph.Entry V f y i := p
  exact q.2.2 _ _ _ a.2 r ▸ s

#print axioms KP.hered_iff
#print axioms Collapse.elements
end
end GapStudy.Separation
