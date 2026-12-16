import GapNext.Links

/-! Internal finite choice for uniformly bounded tests on tuple entries.
An existing valuation domain bounds every partial result. -/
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
variable {R₁ : U → U → Prop}

theorem Link.left_values (h : Link H P R₁ f g) : Val.FunctionTo V P f := by
  obtain ⟨n,m,a,_⟩ := h
  exact ⟨n,fun _ l => H.least.2 _ l _ m,a⟩

theorem Link.right_values (h : Link H P R₁ f g) : Val.FunctionTo V P g := h.reverse.left_values

theorem Link.to_dom (h : Link H P R₁ f g) (domain : Val.Domain V B D)
    (range : ∀ x y, R₁ x y → Mem V y B) : Mem V g D := by
  obtain ⟨n,k,a,_⟩ := h.right_values
  refine (domain.1 _).mpr ⟨n,k,a,?_⟩
  intro i y p
  obtain ⟨x,_,h⟩ := h.right p
  exact range _ _ h

theorem Link.pull_legal (h : Link H P R₁ f g) (m : Mem V g D)
    (k : Levels.Legal V (Truth.tests V) A E u f) : Levels.Legal V (Truth.tests V) B D u g := by
  obtain ⟨_,n,t,l,s,q⟩ := k
  exact ⟨m,n,t,h.eq_domain l,s,q⟩

theorem Link.choose_right (H : HeadData V) (small : HeadClock.Small₂ V R₁)
    (bound : PacketTower.Below V B P) (domain : Val.Domain V B D)
    (source : Val.FunctionTo V P f)
    (get : ∀ i x, Graph.Entry V f i x → ∃ y, Mem V y B ∧ R₁ x y) :
    ∃ g, Mem V g D ∧ Link H P R₁ f g := by
  obtain ⟨n,fin,l,rng⟩ := source
  let Q := fun k => ∃ g, Mem V g D ∧ GraphOn V P g k ∧
    ∀ i, Mem V i k → MatchAt V P R₁ f g i
  have defn : Def V {id} Q := by
    refine some_in (.const D) ?_
    intro Y Δ π m g a
    refine (graph_small (.const P) a (m.term PacketTower.ident)).and ?_
    refine all_in (m.term PacketTower.ident) ?_
    intro Z Θ ρ e i w
    exact match_small (R':=fun _ => R₁) (fun _ _ _ _ b c => small b c)
      (.const f) (e.term a) w
  have total : Q n := by
    refine defined_step H defn (fin _ H.least.1) ?_ ?_
    · intro k z
      obtain ⟨g,v,e⟩ := domain.2.1
      obtain ⟨u,_,d,r⟩ := (domain.1 g).mp v
      have eq : u=k := by
        apply Check.ext H
        intro i
        refine iff_of_false ?_ (z _)
        intro l
        obtain ⟨_,⟨_,m,_⟩,_⟩ := d.2 i l
        exact e _ m
      exact ⟨g,v,⟨eq ▸ d,fun i x w => bound _ (r _ _ w)⟩,fun _ t => (z _ t).elim⟩
    rintro k j h s ⟨g,v,⟨b,r⟩,w⟩
    obtain ⟨x,p,_⟩ := l.2 _ h
    obtain ⟨y,m,d⟩ := get k x p
    obtain ⟨u,t,e,_,gu,_,step,entry,prev⟩ := domain.push H v b m
    obtain rfl := Check.ext H j t (fun i => (s i).trans (step i).symm)
    refine ⟨u,e,graph_of_fn (fn_mono ((domain.1 u).mp e) bound) gu,?_⟩
    intro i mt
    rcases (s _).mp mt with f'|rfl
    · obtain ⟨x,b,y,c,p,q,t⟩ := w _ f'
      exact ⟨x,b,y,c,p,prev _ _ q,t⟩
    exact ⟨x,rng _ _ p,y,bound _ m,p,entry,d⟩
  obtain ⟨g,u,v,w⟩ := total
  exact ⟨g,u,n,fin _ H.least.1,⟨l,rng⟩,v,w⟩

theorem Link.choose_left (H : HeadData V) (small : HeadClock.Small₂ V R₁)
    (bound : PacketTower.Below V B P) (domain : Val.Domain V B D)
    (source : Val.FunctionTo V P f)
    (get : ∀ i y, Graph.Entry V f i y → ∃ x, Mem V x B ∧ R₁ x y) :
    ∃ g, Mem V g D ∧ Link H P R₁ g f := by
  obtain ⟨g,m,l⟩ := Link.choose_right (R₁:=fun y x => R₁ x y) H
    (fun x y => small y x) bound domain source get
  exact ⟨g,m,l.reverse⟩

#print axioms Link.choose_right
#print axioms Link.choose_left
end GapStudy.GapNext

