import GapNext.Tower

/-! Passing bounded tests across a synchronized row. A supply of
all formulas of internal finite length lies inside any transitive
carrier containing ω and closed under pairing and adjoining. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g h i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K P R T W : U}


theorem pair_in (H : HeadData V) (cl : Closed V B) (m : Mem V x B) (n : Mem V y B)
    (r : Graph.Pair V z x y) : Mem V z B := by
  obtain ⟨w,a,q⟩ := cl.pair x y m n
  exact Val.Bounded.pair_unique H q r ▸ a

theorem syntax_in (H : HeadData V) (cl : Closed V B) (tr : Head.Trans V B)
    (w : Mem V H.omega B) (p : Parse.Well V f n) : Mem V f B := by
  obtain ⟨_,b,h,k⟩ := p
  obtain ⟨bad,test⟩ := Window.cut_set H (Def.mem PacketTower.ident (.const B)).neg b
  by_contra none
  apply Parse.Descent.no_descent H bad ⟨f,(test f).mpr ⟨h,none⟩⟩
  intro x t
  obtain ⟨l,no⟩ := (test x).mp t
  obtain ⟨i,u,v,form⟩ := k x l
  have mi := tr _ w _ (v _ H.least.1)
  have close {r : ℕ} (m : Parse.Node V x i r u) (q : Mem V u B) : False := by
    obtain ⟨_,_,d,o,s⟩ := m
    exact no (pair_in H cl mi (pair_in H cl (tr _ w _ (PacketTower.numeral H s)) q o) d)
  by_contra fail
  have four {r : ℕ} (m : Parse.Node V x i r u) (b : Mem V u b) : False :=
    close m (Classical.byContradiction fun a => fail
      (.inl ⟨u,(test u).mpr ⟨b,a⟩,m.down (i:=0) rfl⟩))
  rcases form with ⟨m,_,_,d,s,r⟩|⟨m,b,_⟩|⟨m,y,z,d,m1,m2⟩|⟨m,_,_,b,_⟩
  · have e := pair_in H cl (tr _ mi _ s) (tr _ mi _ r) d
    exact m.elim (fun t => close t e) (fun t => close t e)
  · exact four m b
  · have val (a) (mb : Mem V a b) (p : a=y ∨ a=z) : Mem V a B := by
      by_contra absent
      exact fail (.inr ⟨a,(test _).mpr ⟨mb,absent⟩,m.down (i:=2)
        (Parse.Descent.below d p (k:=0) rfl)⟩)
    exact close m (pair_in H cl (val y m1.1 (.inl rfl)) (val z m2.1 (.inr rfl)) d)
  exact four m b

namespace Tower
variable (S : Tower H P q)

theorem read {i' : X → U} {Q : X → U → U → U → Prop}
    (a : Term Γ i')
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ l d t : Y → U, Term Δ l → Term Δ d → Term Δ t →
      Def V Δ (fun y => Q (π y) (l y) (d y) (t y))) :
    Def V Γ (fun x => Levels.Through V q (i' x) ∧
      Q x (S.L (i' x)) (S.D (i' x)) (S.T (i' x))) := by
  let p := BoundedDef.Map.fst Γ (id : U → U)
  let r := BoundedDef.Map.fst (up Γ id) (id : U → U)
  let s := BoundedDef.Map.fst (up (up Γ id) id) (id : U → U)
  let m := p.trans (r.trans s)
  let v := ((Term.snd Γ (id : U → U)).fst id).fst id
  let w := (Term.snd (up Γ (id : U → U)) (id : U → U)).fst id
  let t := Term.snd (up (up Γ (id : U → U)) id) (id : U → U)
  apply (exists_mem (.const P) (exists_mem (.const P) (exists_mem (.const P)
    ((S.record (m.term a) v w t).and (h _ m _ _ _ v w t))))).congr
  intro x
  constructor
  · rintro ⟨l,_,d,_,u,_,⟨p,e,f,g⟩,w⟩
    change S.L (i' x) = l at e
    change S.D (i' x) = d at f
    change S.T (i' x) = u at g
    subst l d u
    exact ⟨p,w⟩
  intro e
  obtain ⟨a,b,c⟩ := S.inside e.1
  exact ⟨_,a,_,b,_,c,⟨e.1,rfl,rfl,rfl⟩,e.2⟩

theorem arg {i' x' : X → U} (a : Term Γ i') (b : Term Γ x') :
    Def V Γ (fun x => Levels.Through V q (i' x) ∧ Mem V (x' x) (S.L (i' x))) :=
  S.read (Q:=fun x l _ _ => Mem V (x' x) l) a (fun _ p _ _ _ v _ _ => Def.mem (p.term b) v)

theorem val {i' x' : X → U} (a : Term Γ i') (b : Term Γ x') :
    Def V Γ (fun x => Levels.Through V q (i' x) ∧ Mem V (x' x) (S.D (i' x))) :=
  S.read (Q:=fun x _ d _ => Mem V (x' x) d) a (fun _ p _ _ _ _ v _ => Def.mem (p.term b) v)

theorem level {i} (m : Levels.Through V q i) : PacketTower.Below V (S.L i) P :=
  S.store.trans _ (S.inside m).1

theorem assignments {i} (m : Levels.Through V q i) : PacketTower.Below V (S.D i) P :=
  S.store.trans _ (S.inside m).2.1

theorem base_in : PacketTower.Below V S.root P :=
  fun _ l => S.level (.inr rfl) _ (S.base_below (.inr rfl) _ l)

theorem birth_of_limit {i} (m : Levels.Through V q i) (a : Mem V x (S.L i)) :
    Mem V x S.root ∨ ∃ j, Mem V j i ∧ ∃ f v, Levels.Legal V (Truth.tests V) (S.L j) (S.D j) f v ∧
      Levels.Defines V (Truth.tests V) (S.L j) (S.D j) (S.T j) f v x := by
  let K := fun b => Mem V x (S.L b)
  have defn : Def V {id} (fun b => Levels.Through V q b ∧ K b) :=
    S.arg ident (.const _)
  have first : ∃ b, Levels.Through V i b ∧ Mem V x (S.L b) ∧ ∀ z, Mem V z b → ¬ K z := by
    by_cases p : ∃ b, Mem V b i ∧ Levels.Through V q b ∧ K b
    · obtain ⟨b,l,⟨_,h⟩,v⟩ := minimal H (m.ord S.ord) defn p
      exact ⟨b,.inl l,h,fun z r e => v z r ⟨.inl (m.down S.ord ((m.ord S.ord).1 _ l _ r)),e⟩⟩
    exact ⟨i,.inr rfl,a,fun z r e => p ⟨z,r,.inl (m.down S.ord r),e⟩⟩
  obtain ⟨b,l,h,v⟩ := first
  have t := Levels.Through.trans S.ord m l
  by_cases z : Index.Zero V b
  · exact .inl (S.atZero t z ▸ h)
  by_cases w : ∃ j, Levels.Before V j b
  · obtain ⟨j,e⟩ := w
    exact .inr ⟨j,l.down (m.ord S.ord) e.1,(S.step e t).1 _ h⟩
  obtain ⟨u,r,k⟩ := S.limit t z w x h
  exact (v u r k).elim

end Tower
#print axioms syntax_in
#print axioms Tower.read
#print axioms Tower.birth_of_limit
end GapStudy.GapNext

