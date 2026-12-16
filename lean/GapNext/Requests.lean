import GapNext.Coverage

/-! Four families of bounded requests on old names. They ask for a
literal value, an earlier name, an element separating two distinct
sets, and a witness to an existential Tarski clause. -/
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


variable {b' y' i' f' r' z' x' : X → U}

def PairAsk (H : HeadData V) (R : U → U → U → Prop) (p z : U) :=
  ∃ x, Mem V x H.carrier ∧ ∃ y, Mem V y H.carrier ∧ Graph.Pair V p x y ∧ R x y z

def Small₃ (V : ℕ → U → U → Prop) (R : U → U → U → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} {u v w : X → U}, Term Γ u → Term Γ v → Term Γ w →
    Def V Γ (fun x => R (u x) (v x) (w x))

theorem pair_ask_small (H : HeadData V) {R : U → U → U → Prop}
    (s : Small₃ V R) : HeadClock.Small₂ V (PairAsk H R) := by
  intro X Γ p z d e
  refine some_in (.const H.carrier) ?_
  intro Y Δ π a x l
  refine some_in (.const H.carrier) ?_
  intro Z Θ ρ b y m
  let t := a.trans b
  exact (pair (t.term d) (b.term l) m).and (s (b.term l) m (t.term e))

def Performs (H : HeadData V) (B : U) (R : U → U → Prop) :=
  ∀ x, Mem V x B → (∃ y, Mem V y H.carrier ∧ R x y) → ∃ y, Mem V y B ∧ R x y

theorem Performs.pair {R : U → U → U → Prop} (p : Performs H B (PairAsk H R))
    (ok : BaseOK H B) (mx : Mem V x B) (my : Mem V y B)
    (h : ∃ z, Mem V z H.carrier ∧ R x y z) : ∃ z, Mem V z B ∧ R x y z := by
  obtain ⟨a,b,k⟩ := ok.closed.pair _ _ mx my
  obtain ⟨t,g,f⟩ := h
  obtain ⟨z,w,_,_,_,_,l,d⟩ := p a b ⟨t,g,x,ok.sub _ mx,y,ok.sub _ my,k,f⟩
  obtain ⟨rfl,rfl⟩ := k.injective l
  exact ⟨z,w,d⟩

namespace Tower
variable (S : Tower H P q)

def Rename (z i u : U) :=
  ∃ x, Mem V x P ∧ S.Value z x ∧ S.At i u x

def Separate (z w u : U) :=
  ∃ x, Mem V x P ∧ ∃ y, Mem V y P ∧ ∃ a, Mem V a P ∧
    S.Value z x ∧ S.Value w y ∧ S.Value u a ∧ Mem V a x ∧ ¬Mem V a y

def Witness (i f r z : U) :=
  Levels.Through V q i ∧ ∃ v, Mem V v (S.D i) ∧ Link H P (S.At i) r v ∧
    ∃ y, Mem V y (S.L i) ∧ S.At i z y ∧
      ∃ w, Mem V w (S.D i) ∧ Val.Bounded.Grows V H.omega (S.L i) v y w ∧
        Graph.Entry V (S.T i) f w

def Search (i p z : U) := PairAsk H (S.Witness i) p z

inductive Need
  | old | rename | difference | truth
  deriving DecidableEq

instance : Fintype Need where
  elems := {.old,.rename,.difference,.truth}
  complete n := by cases n <;> simp

def query : Need → U → U → Prop
  | .old => S.Value
  | .rename => PairAsk H S.Rename
  | .difference => PairAsk H S.Separate
  | .truth => PairAsk H S.Search

theorem rename_small : Small₃ V S.Rename := by
  intro X Γ z i u a b c
  exact exists_mem (.const P) ((S.value_small (a.fst id) (Term.snd _ _)).and
    (S.at_small (b.fst id) (c.fst id) (Term.snd _ _)))

theorem separate_small : Small₃ V S.Separate := by
  intro X Γ z w u a b c
  refine some_in (.const P) ?_
  intro Y Δ π d x p
  refine some_in (.const P) ?_
  intro Z Θ ρ e y s
  refine some_in (.const P) ?_
  intro T Ξ σ f r t
  let j := e.trans f
  let k := d.trans j
  exact (S.value_small (k.term a) (j.term p)).and ((S.value_small (k.term b) (f.term s)).and
    ((S.value_small (k.term c) t).and ((Def.mem t (j.term p)).and (Def.mem t (f.term s)).neg)))

theorem witness_small (a : Term Γ i') (b : Term Γ f') (c : Term Γ r') (e : Term Γ z') :
    Def V Γ (fun u => S.Witness (i' u) (f' u) (r' u) (z' u)) := by
  refine S.read (Q:=fun x L D T => ∃ v, Mem V v D ∧ Link H P (S.At (i' x)) (r' x) v ∧
    ∃ y, Mem V y L ∧ S.At (i' x) (z' x) y ∧
      ∃ w, Mem V w D ∧ Val.Bounded.Grows V H.omega L v y w ∧ Graph.Entry V T (f' x) w) a ?_
  intro Y Δ π d L D T h k l
  refine some_in k ?_
  intro Z Θ ρ t v p
  let m := d.trans t
  have lk := link_small H P (R':=fun z => S.At (i' (π (ρ z))))
    (fun _ w _ _ r s => S.at_small (w.term (m.term a)) r s) (m.term c) p
  refine lk.and (some_in (t.term h) ?_)
  intro W Λ σ u y j
  let n := m.trans u
  refine (S.at_small (n.term a) (n.term e) j).and (some_in (u.term (t.term k)) ?_)
  intro Q Ξ τ o z r
  let r0 := t.trans (u.trans o)
  exact (grows_small H (r0.term h) ((u.trans o).term p) (o.term j) r).and
    (Def.entry (r0.term l) ((n.trans o).term b) r)

theorem search_small : Small₃ V S.Search := by
  intro X Γ i p z a b c
  refine some_in (.const H.carrier) ?_
  intro Y Δ π d f k
  refine some_in (.const H.carrier) ?_
  intro Z Θ ρ e r l
  let t := d.trans e
  exact (pair (t.term b) (e.term k) l).and (S.witness_small (t.term a) (e.term k) l (t.term c))

theorem query_small (i : Need) : HeadClock.Small₂ V (S.query i) := by
  cases i with
  | old => exact S.value_bounded
  | rename => exact pair_ask_small H S.rename_small
  | difference => exact pair_ask_small H S.separate_small
  | truth => exact pair_ask_small H S.search_small

end Tower
#print axioms Tower.query_small
end GapStudy.GapNext

