import ZThree.ForceLanguage

/-! The hull may be required to contain the individual members
of every internally countable set it contains below the first
uncountable stage. Functions are evaluated with both the argument
and a bound on the output available as parameters.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {a μ t : Obj D} {A K : Space D} {r : ℕ}

def FullBelow (K : Space D) (t : Obj D) :=
  ∀ x, mem x t → Inside K x → Sub x t

def ClosedNext (t : Obj D) := ∀ x, mem x t → mem (adj x x) t

theorem demand_successor (s : Setting W (level A) μ) (u : Limit A) :
    Demand W (level A) μ ClosedNext := by
  refine (Demand.witness s prev_low).weaken ?_
  intro t _ k h x m
  have y := (mem_level _ _).mp (k _ m)
  have v := (mem_level _ _).mpr (in_adj u y y)
  obtain ⟨z,q,e⟩ := h x m ⟨_,v,rfl⟩
  exact (show z=adj x x from e) ▸ q

theorem Working.count_graph (h : Working W (r+1) (ordinal K)) (p : Inside K a) :
    ∃ g, Inside K g ∧ Onto (omegaObj D) a g :=
  (h.first.inherit_cover h.schemas h.numbers h.numbers.reservoir h.is_limit
    ((mem_ordinal _ _).mp h.omega_lt).1 p).mpr (h.countable_below p)

def Enumerated (a : Obj D) (x : Obj D) := ∃ g, mem g a ∧ Onto (omegaObj D) x g

theorem demand_enumeration (s : Setting W a μ) :
    Demand W a μ (fun t => ∀ x, mem x t → Enumerated a x → Enumerated t x) := by
  have p : LocalRelation W (Onto (omegaObj D)) :=
    fun _ _ _ _ x y => plain_onto (Mark.const s.numerical.omega) x y
  exact Demand.witness s p

def Evaluates (t : Obj D) :=
  ∀ g b i, mem g t → mem b t → mem i t →
    (∃ y, mem y b ∧ At g i y) → ∃ y, mem y t ∧ mem y b ∧ At g i y

theorem demand_evaluate (s : Setting W a μ) (tr : Trans a) :
    Demand W a μ Evaluates := by
  let R := fun w : (Obj D × Obj D) × Obj D => fun y => mem y w.1.2 ∧ At w.1.1 w.2 y
  let τ := extra (TwoArgs D)
  have h : Plain W (extra τ) (fun w => R w.1 w.2) := by
    let k := Mark.snd W τ
    exact (Plain.mem k (Mark.right W).fst.fst).and
      (Plain.entry (Mark.left W).fst.fst (Mark.snd _ _).fst k)
  refine (((Track.two s).up s).reflect (P:=R) s h).weaken ?_
  rintro t _ u g x b i p q l ⟨y,m,d⟩
  exact g _ ((in_two p q).bind l) ⟨y,tr _ (u _ q) _ m,m,d⟩

theorem full_demand (h : Working W (r+1) (ordinal K))
    (s : Setting W (level A) μ) (u : K < A) :
    Demand W (level A) μ (fun t => Sub (omegaObj D) t → FullBelow K t) := by
  refine ((demand_enumeration s).and s (demand_evaluate s (level_trans _))).weaken ?_
  rintro t _ _ ⟨e,d⟩ n x m p
  obtain ⟨g,l,v⟩ := h.count_graph p
  obtain ⟨q,b,k⟩ := e x m ⟨g,(mem_level _ _).mpr (l.up u.1),v⟩
  intro y w
  obtain ⟨i,f,a⟩ := k.1 _ w
  obtain ⟨z,c,r,h⟩ := d q x i b m (n _ f) ⟨_,w,a⟩
  exact k.2 _ f _ r _ w h a ▸ c

#print axioms full_demand
#print axioms demand_successor
end GapStudy.ThreeSort.Local.Obj
