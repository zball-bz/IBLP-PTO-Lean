import KPLevels.Knit

/-! Closure properties needed for the head model. All choices in
this file are collections of witnesses for bounded tests. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

structure HeadRoom (V : Relation U) (w z : U) : Prop where
  kp : KP V
  construct : Constructible Truth.checks V
  least : Head.Omega V w
  view : IsHead V w z
  omega : Mem V w z

namespace HeadRoom
variable (A : HeadRoom V w z)
include A

theorem tr : Head.Trans V z := A.view.trans

theorem hc (m : Mem V x z) : Hered V w x := (A.view _).mp m

theorem counts (m : Mem V x z) : ∃g, Injection V x w g := (A.hc m).counted

variable [Nonempty U]

theorem collect (k : Injection V x w g) (l : Sub V x z) : Mem V x z :=
  (A.view _).mpr (A.kp.hereditary A.construct A.least k (fun _ h => A.hc (l _ h)))

theorem subset (l : Mem V x z) (m : Sub V y x) : Mem V y z :=
  (A.view _).mpr ((A.hc l).sub A.kp A.least m)

theorem double (m : Mem V x z) (n : Mem V y z) (h : KDouble V t x y) : Mem V t z := by
  obtain ⟨g,q⟩ := A.kp.double_counted A.least h
  apply A.collect q
  intro k l
  rcases (h _).mp l with rfl|rfl <;> assumption

theorem safe : SafeHull V z := by
  refine ⟨A.tr,?_,?_⟩
  · intro x m
    obtain ⟨u,e⟩ := A.kp.get_sum x
    exact ⟨u,(A.view _).mpr ((A.hc m).sum A.kp A.least e),e⟩
  intro x m y n
  obtain ⟨u,e⟩ := A.kp.facts.double x y
  exact ⟨u,A.double m n e,e⟩

theorem pair (m : Mem V x z) (n : Mem V y z) (h : Graph.Pair V t x y) : Mem V t z := by
  obtain ⟨u,v,p,q,r⟩ := h
  exact A.double (A.double m m p) (A.double m n q) r

theorem by_cover {P : U → U → Prop} (m : Mem V a z) (s : Sub V b z)
    (p : Def V (up {id} id) (fun z : U × U => P z.1 z.2))
    (t : ∀y, Mem V y b → ∃x, Mem V x a ∧ P x y) (e : SingleOn V a P) : Mem V b z := by
  obtain ⟨f,q⟩ := A.counts m
  let R := fun y i => ∃x, Mem V x a ∧ Graph.Entry V f x i ∧ P x y
  have d : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by
    apply dSome (.const _)
    apply Def.and
    · kp_form
    exact Stages.reindex p (.snd _ _) ((ident.fst id).fst id)
  have h : Nonempty (Labeling V b w) := by
    refine ⟨R,d,?_,?_⟩
    · intro y n
      obtain ⟨x,u,v⟩ := t _ n
      obtain ⟨i,k,h⟩ := q.1 _ u
      exact ⟨i,k,x,u,h,v⟩
    rintro y y' _ _ _ _ ⟨x,k,i,r⟩ ⟨x',_,i',r'⟩
    obtain rfl := q.2.2 _ _ _ i i'
    exact e k r r'
  obtain ⟨L⟩ := h
  obtain ⟨g,k⟩ := L.pin A.kp (A.kp.omega_ord A.least)
  exact A.collect k s

theorem map (m : Mem V a z) (s : Graph.OnDomain V f a)
    (t : ∀x y, Graph.Entry V f x y → Mem V y z) : Mem V f z := by
  let P := fun x p => ∃y, Mem V y z ∧ Graph.Pair V p x y ∧ Graph.Entry V f x y
  refine A.by_cover (P:=P) m ?_ (by unfold P;kp_form) ?_ ?_
  · intro p l
    obtain ⟨x,y,k,e⟩ := s.1 _ l
    exact A.pair (A.tr _ m _ k) (t _ _ ⟨_,l,e⟩) e
  · intro p l
    obtain ⟨x,y,k,e⟩ := s.1 _ l
    exact ⟨_,k,_,t _ _ ⟨_,l,e⟩,e,_,l,e⟩
  rintro x _ u v ⟨y,_,q,r⟩ ⟨y',_,p,s0⟩
  obtain rfl := s.single r s0
  exact (A.kp.facts.pair_eq q).trans (A.kp.facts.pair_eq p).symm

theorem enumerate (m : Mem V a z) (u : Mem V x a) :
    ∃f, Mem V f z ∧ Graph.Surj V f w a := by
  obtain ⟨_,q⟩ := A.counts m
  obtain ⟨f,l⟩ := A.kp.surject q u
  exact ⟨f,A.map A.omega l.1 (fun _ _ t => A.tr _ m _ ((l.2 _).mpr ⟨_,t⟩)),l⟩

theorem choose (m : Mem V a z) (t : ∀x, Mem V x a → ∃y, Mem V y x) :
    ∃f, Mem V f z ∧ Graph.OnDomain V f a ∧ Graph.Selects V f := by
  obtain ⟨b,g,r⟩ := A.kp.uniform A.construct (R:=fun x y => Mem V y x)
    (Def.mem (.snd _ _) (ident.fst _)) (a:=a) t
  obtain ⟨f,l,e⟩ := A.kp.clean a b g
  have h : Graph.OnDomain V f a := by
    refine ⟨l,?_⟩
    intro x k
    obtain ⟨y,v,s⟩ := r.1 x k
    exact ⟨y,(e _ _).mpr ⟨k,v,s⟩,fun _ u => r.2.1 k ((e _ _).mp u).2.2 s⟩
  have j : Graph.Selects V f :=
    fun _ _ u => (r.2.2 _ _ ((e _ _).mp u).2.2).2.2
  exact ⟨f,A.map m h (fun _ _ g => A.tr _ (A.tr _ m _ (h.domain g)) _ (j _ _ g)),h,j⟩

#print axioms safe
#print axioms choose
#print axioms enumerate
end HeadRoom
end
end GapStudy.Separation
