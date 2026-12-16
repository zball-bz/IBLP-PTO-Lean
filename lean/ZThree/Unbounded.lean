import ZThree.SmallValues

/-!
The diagonal bound required for the unbounded endpoint of the
constructible hierarchy. An indexed class which lists the strict
predecessors of a height gives an internal initial embedding. No
indexed class can list all the height types, even allowing duplicates.
-/
namespace GapStudy.ThreeSort.Local.Height.Indexed
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {r : ℕ}
    {P : M.R → Prop} {V : M.R → Height B}
    {A D : Height B} {x y i j : M.R}

def ListsBelow (P : M.R → Prop) (V : M.R → Height B) (A : Height B) :=
  ∀ i, A.has i → ∃ x, P x ∧ Eqv (V x) (A.cut i)

def Enumerates (P : M.R → Prop) (V : M.R → Height B) :=
  ∀ A, ∃ x, P x ∧ Eqv (V x) A

def Link (V : M.R → Height B) (A D : Height B) (i x : M.R) :=
  A.has i ∧ D.has x ∧ Eqv (V x) (A.cut i)

theorem match_order (d : ∀ x, D.has x ↔ Rep P V x)
    (o : ∀ x y, D.lt x y ↔ Smaller P V x y)
    (a : Link V A D i x) (b : Link V A D j y) : A.lt i j ↔ D.lt x y := by
  have px := ((d _).mp a.2.1).1
  have py := ((d _).mp b.2.1).1
  rw [o,←lt_cut a.1 b.1]
  exact ⟨fun p => ⟨px,py,a.2.2.1.lt_trans (p.le_trans b.2.2.2)⟩,
    fun p => a.2.2.2.lt_trans (p.2.2.le_trans b.2.2.1)⟩

theorem covered (u : Indexed P V) (t : LevelCA M (r+1)) (l : ListsBelow P V A)
    (d : ∀ x, D.has x ↔ Rep P V x) : Covers A (Link V A D) := by
  intro i a
  obtain ⟨x,b,e⟩ := l i a
  obtain ⟨y,k,v⟩ := u.rep_exists t b
  exact ⟨y,a,(d y).mpr k,v.symm.trans e⟩

theorem initial_link (u : Indexed P V) (t : LevelCA M (r+1)) (l : ListsBelow P V A)
    (d : ∀ x, D.has x ↔ Rep P V x)
    (o : ∀ x y, D.lt x y ↔ Smaller P V x y) :
    Initial A D (Link V A D) := by
  constructor
  · intro X Γ i x m n
    refine ((D.has_def n).and (u.point A n m)).congr ?_
    exact fun _ => ⟨fun h => ⟨h.2.2.1,h.1,h.2.2.2⟩,fun h =>
      ⟨h.2.1,((d _).mp h.2.1).1,h.1,h.2.2⟩⟩
  · exact fun h => ⟨h.1,h.2.1⟩
  · intro i x h j a b
    obtain ⟨y,p⟩ := u.covered t l d j a
    exact ⟨y,(match_order d o p h).mp b,p⟩
  intro i x h y a b
  have e := ((o y x).mp b).2.2.le_trans h.2.2.1
  obtain ⟨j,r,z⟩ := lt_iff_cut.mp e
  obtain ⟨m,n⟩ := (A.cut_domain i j).mp r
  exact ⟨j,n,m,a,z.trans (cut_of_cut m h.1 n)⟩

theorem bound (u : Indexed P V) (t : LevelCA M (r+1)) :
    ∃ D : Height B, ∀ A, ListsBelow P V A → Le A D := by
  obtain ⟨D,d,o⟩ := u.reps t
  exact ⟨D,fun _ l => ⟨_,u.initial_link t l d o,u.covered t l d⟩⟩

theorem proper_bound (u : Indexed P V) (t : LevelCA M (r+1)) :
    ∃ D : Height B, ∀ x, P x → ListsBelow P V (V x) → Lt (V x) D := by
  obtain ⟨D,d,o⟩ := u.reps t
  refine ⟨D,?_⟩
  intro x p l
  obtain ⟨y,q,e⟩ := u.rep_exists t p
  refine initial_gap (u.initial_link t l d o) (u.covered t l d) ((d y).mpr q) ?_
  intro a h
  exact (cut_lt h.1).2 (e.1.trans h.2.2.1)

theorem no_enumeration (u : Indexed P V) (t : LevelCA M (r+1)) :
    ¬ Enumerates P V := by
  intro all
  obtain ⟨D,l⟩ := u.proper_bound t
  obtain ⟨x,p,q⟩ := all D
  exact (l x p (fun _ _ => all _)).2 q.2

/-- A version in which the difficult verification is local to the
mapping of names. The bound itself is independent of this choice. -/
theorem bounded_values (u : Indexed P V) (t : LevelCA M (r+1))
    (down : ∀ x, P x → ListsBelow P V (V x)) :
    ∃ D : Height B, ∀ x, P x → Lt (V x) D := by
  obtain ⟨D,l⟩ := u.proper_bound t
  exact ⟨D,fun x p => l x p (down x p)⟩

#print axioms initial_link
#print axioms bound
#print axioms no_enumeration
#print axioms bounded_values
end GapStudy.ThreeSort.Local.Height.Indexed
