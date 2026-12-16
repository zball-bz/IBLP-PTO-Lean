import ZThree.Ceiling

/-! One row of the uniform bound. Its first and last positions
bound a lifted sequence of high positions, indexed by every
ordinal below kappa. The restricted sequence has an actual graph
in W, not merely an external description.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T : Space D} {d y z x a b c : Obj D} {r : ℕ}
    {f γ : Obj D → Obj D}

structure Band (W : Scope D) (K S T : Space D) (γ : Obj D → Obj D) : Prop where
  graph : SetMap W (ordinal K) γ
  upper : W.has (ordinal T)
  tall : High W K (ordinal T)
  mid : ∀ i, mem i (ordinal K) → High W K (γ i)
  above : ∀ i, mem i (ordinal K) → mem (ordinal S) (γ i)
  below : ∀ i, mem i (ordinal K) → mem (γ i) (ordinal T)
  strict : ∀ i j, mem i (ordinal K) → mem j (ordinal K) → mem i j → mem (γ i) (γ j)

namespace HighStep

structure Values (W : Scope D) (K : Space D) (d y : Obj D) (f : Obj D → Obj D) : Prop where
  graph : SetMap W (grid K) f
  high : ∀ i, mem i (grid K) → High W K (f i)
  lower : ∀ i, mem i (grid K) → before d (f i)
  higher : ∀ i j, mem i (grid K) → mem j (grid K) → Earlier i j → mem (f i) (f j)
  bound : ∀ i, mem i (grid K) → mem (f i) y

theorem Ceiling.values (p : Prepared W (r+1) K) (u : W.has d) (k : Ceiling W K d y) :
    High W K y ∧ ∃ f, Values W K d y f := by
  obtain ⟨g,h,⟨t,v⟩,z⟩ := k
  have e := equations p (has p) (well p) u
  obtain ⟨f,l,q⟩ := realize_map h v (fun _ _ m => (t.read m).1)
    (fun _ _ _ c b => e.agree h h t t c b)
  have r (i) (m : mem i (grid K)) := (t.read ((q _ _).mpr ⟨m,rfl⟩)).2.2.1
  refine ⟨z.1.1,f,l,fun _ m => (r _ m).1,fun _ m => (r _ m).2.1,?_,?_⟩
  · intro i j m n b
    have a := (q _ _).mpr ⟨m,rfl⟩
    exact (ord_before (r _ m).1.1.1 (r _ n).1.1.1).mp
      ((r _ n).2.2 i m b _ a.bounds.2 a)
  intro i m
  have a := (q _ _).mpr ⟨m,rfl⟩
  exact (ord_before (r _ m).1.1.1 z.1.1.1.1).mp
    (z.1.2.2 i m (by simp [Region]) _ a.bounds.2 a)

noncomputable section
def first (D : Basis M) [OrderedBasis D] (i : M.N) :=
  pair (natObj D i) (natObj D D.B.zero)

def mid (D : Basis M) [OrderedBasis D] (i : M.N) (a : Obj D) :=
  pair (natObj D i) (adj a a)

def last (K : Space D) (i : M.N) := pair (natObj D i) (ordinal K)

theorem first_in (p : Prepared W (r+1) K) (i : M.N) : mem (first D i) (grid K) := by
  have w := p.toWorking.omega_lt
  exact (pair_mem_product _ _ _ _).mpr ⟨nat_mem _ _,(mem_adj _ _ _).mpr
    (.inl ((ordinal_ord _).1 _ w _ (nat_mem _ _)))⟩

theorem mid_in (p : Prepared W (r+1) K) (i : M.N) (m : mem a (ordinal K)) :
    mem (mid D i a) (grid K) :=
  (pair_mem_product _ _ _ _).mpr ⟨nat_mem _ _,(mem_adj _ _ _).mpr (.inl (p.toWorking.succ_lt m))⟩

theorem last_in (K : Space D) (i : M.N) : mem (last K i) (grid K) :=
  (pair_mem_product _ _ _ _).mpr ⟨nat_mem _ _,self_adj _⟩

theorem zero_min (o : Ordinal a) : mem (natObj D D.B.zero) (adj a a) := by
  refine (mem_adj _ _ _).mpr ?_
  exact ordinal_subset (nat_ordinal _ _) o (fun _ h => (nat_zero _ h).elim)

theorem first_mid (i : M.N) (m : mem a (ordinal K)) : Earlier (first D i) (mid D i a) :=
  (lex_pair _ _).mpr (.inr ⟨rfl,zero_min (member_ord (ordinal_ord _) m)⟩)

theorem mid_last (p : Prepared W (r+1) K) (i : M.N) (m : mem a (ordinal K)) :
    Earlier (mid D i a) (last K i) :=
  (lex_pair _ _).mpr (.inr ⟨rfl,p.toWorking.succ_lt m⟩)

theorem mid_lt (i : M.N) (n : Ordinal b) (l : mem a b) : Earlier (mid D i a) (mid D i b) := by
  have q : Sub (adj a a) b := fun _ k =>
    ((mem_adj _ _ _).mp k).elim (n.1 _ l _) (fun e => e.symm ▸ l)
  exact (lex_pair _ _).mpr (.inr ⟨rfl,(mem_adj _ _ _).mpr
    (ordinal_subset (ord_adj (member_ord n l)) n q)⟩)

theorem next_first (K : Space D) (i : M.N) :
    Earlier (last K i) (first D (D.B.succ i)) :=
  (lex_pair _ _).mpr (.inl ((nat_lt D _ _).mpr (D.B.ar.lt_succ i)))

end
end HighStep
#print axioms HighStep.Ceiling.values
end GapStudy.ThreeSort.Local.Obj
