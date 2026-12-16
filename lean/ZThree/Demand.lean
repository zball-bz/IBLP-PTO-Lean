import ZThree.Hull

/-!
Finite requirements on a closure can be combined without choosing
a common arity for all operations. A partial witness operation is
implemented by the first available witness, so there is no arbitrary
choice of a function on the whole domain.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b μ t : Obj D} {R : Obj D → Obj D → Obj D → Prop}
    {P Q : Obj D → Prop} {r : ℕ}

structure Setting (W : Scope D) (a μ : Obj D) : Prop where
  dom : W.has a
  pair : ∀ x y, mem x a → mem y a → mem (pair x y) a
  basis : Reservoir W μ
  numerical : Numerical W
  schemas : Schemas W 1

def Demand (W : Scope D) (a μ : Obj D) (P : Obj D → Prop) :=
  ∃ R, Rule W a μ R ∧ ∀ t, W.has t → Sub t a → Closed a R t → P t

def Paired (t : Obj D) := ∀ x y, mem x t → mem y t → mem (pair x y) t

namespace Demand
variable (s : Setting W a μ)

theorem weaken (p : Demand W a μ P)
    (h : ∀ t, W.has t → Sub t a → P t → Q t) : Demand W a μ Q := by
  obtain ⟨R,k,u⟩ := p
  exact ⟨R,k,fun _ w d b => h _ w d (u _ w d b)⟩

include s in
theorem and (p : Demand W a μ P) (q : Demand W a μ Q) :
    Demand W a μ (fun t => P t ∧ Q t) := by
  obtain ⟨R,k,u⟩ := p
  obtain ⟨T,l,v⟩ := q
  refine ⟨_,k.or l s.basis.coding s.basis.distinct s.schemas,?_⟩
  exact fun _ h t w =>
    ⟨u _ h t (fun _ i _ j _ m p => w _ i _ j _ m (.inl p)),
     v _ h t (fun _ i _ j _ m p => w _ i _ j _ m (.inr p))⟩

include s in
theorem pair : Demand W a μ Paired := by
  have k : Rule W a μ (fun i j z => z=Obj.pair i j) :=
    Rule.function s.basis.coding s.dom (fun _ _ _ _ _ x y z => Plain.pair z x y)
      (fun _ _ _ _ _ _ _ _ u v => u.trans v.symm)
  exact ⟨_,k,fun _ _ d h i j p q => h i p j q _ (s.pair _ _ (d _ p) (d _ q)) rfl⟩

include s in
theorem trivial : Demand W a μ (fun _ => True) :=
  (pair s).weaken fun _ _ _ _ => True.intro

include s in
theorem all_list {I : Type} (p : I → Obj D → Prop) (l : List I)
    (h : ∀ i ∈ l, Demand W a μ (p i)) :
    Demand W a μ (fun t => ∀ i ∈ l, p i t) := by
  induction l with
  | nil => exact (trivial s).weaken fun _ _ _ _ _ m => by cases m
  | cons x xs ih =>
    have w := ih fun _ u => h _ (List.mem_cons_of_mem _ u)
    refine ((h x (.head _)).and s w).weaken ?_
    rintro t _ _ ⟨p,q⟩ i m
    rcases List.mem_cons.mp m with rfl|u
    · exact p
    exact q _ u

include s in
theorem realize (p : Demand W a μ P) (v : W.has b) (h : Sub b a) (e : Covers W μ b) :
    ∃ t, W.has t ∧ Sub b t ∧ Sub t a ∧ Covers W μ t ∧ P t := by
  obtain ⟨R,k,u⟩ := p
  obtain ⟨t,l,f,m,w,g⟩ := k.hull s.schemas s.numerical s.basis s.dom v h e
  exact ⟨t,l,f,m,g,u _ l m w⟩

end Demand

theorem Schemas.one (p : Schemas W (r+1)) : Schemas W 1 :=
  ⟨fun _ k => p.rules _ (by omega),fun _ k => p.collect _ (by omega),
    fun _ k => p.sigma _ (by omega)⟩

theorem stage_setting {S : Space D} (s : Schemas W (r+1)) (n : Numerical W) (l : Space.Limit S)
    (p : W.has (level S)) (m : Reservoir W μ) : Setting W (level S) μ :=
  ⟨p,fun _ _ h k => (mem_level _ _).mpr (in_pair l ((mem_level _ _).mp h)
    ((mem_level _ _).mp k)),m,n,s.one⟩

#print axioms Demand.realize
#print axioms stage_setting
end GapStudy.ThreeSort.Local.Obj
