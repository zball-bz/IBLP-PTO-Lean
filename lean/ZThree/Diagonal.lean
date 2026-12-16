import ZThree.UniformNames

/-!
The common height bound in the presence of noncanonical names.
The external function V picks representatives only in this proof.
The representation of comparisons in the model never uses that
function, not even as a hidden parameter.
-/
namespace GapStudy.ThreeSort.Local.Height
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {r : ℕ}
  {V : M.R → Height B} {K : M.R → M.F → M.F → Prop}

theorem empty (B : Alphabet M) : ∃ D : Height B, ∀ x, ¬ D.has x := by
  obtain ⟨D,d,_⟩ := make (B:=B) (P:=fun _ => False) (E:=fun _ _ => False)
    (fun _ => Simple.bot _) (fun _ _ => Simple.bot _) (fun _ h => h.elim)
    ⟨fun _ h => h.elim,fun _ _ _ h => h.elim,fun _ _ h => h.elim⟩
    (fun _ ⟨_,h,_⟩ => h.elim)
  exact ⟨D,fun _ h => (d _).mp h⟩

namespace Names

def Reads (K : M.R → M.F → M.F → Prop) (x : M.R) (D : Height B) := K x D.carrier D.rel

theorem representatives (n : Names B r K) :
    ∃ V : M.R → Height B, ∀ x, active K x → Reads K x (V x) := by
  classical
  obtain ⟨D,_⟩ := empty B
  refine Classical.axiomOfChoice (r:=fun x (D : Height B) => active K x → Reads K x D) ?_
  intro x
  by_cases p : active K x
  · obtain ⟨d,e,h⟩ := p
    exact ⟨⟨d,e,n.legit h⟩,fun _ => h⟩
  exact ⟨D,fun h => (p h).elim⟩

theorem reads_eq (n : Names B r K) (p : ∀ x, active K x → Reads K x (V x))
    {x : M.R} {d e : M.F} (z : K x d e) :
    Eqv (V x) (⟨d,e,n.legit z⟩ : Height B) :=
  n.single (p x ⟨_,_,z⟩) z

theorem indexed (n : Names B r K) (t : LevelCA M (r+1))
    (p : ∀ x, active K x → Reads K x (V x)) :
    Indexed (active K) V := by
  obtain ⟨U,u⟩ := (n.active_def (realId M)).realizeR t
  obtain ⟨L,l⟩ := positive_family B t n.less_def
  constructor
  · exact fun a => (Simple.elem a (Term.const U)).congr fun _ => u _
  · exact fun x h => n.supported (p _ h)
  · intro X Γ x y a b
    refine (B.edge_def (Term.const L) a b).congr fun z => (l _ _).trans ?_
    constructor
    · rintro ⟨d,e,q,f,w,v,h⟩
      let A : Height B := ⟨d,e,n.legit w⟩
      let D : Height B := ⟨q,f,n.legit v⟩
      have h' := (codedLT_iff A D).mp h
      exact ⟨⟨_,_,w⟩,⟨_,_,v⟩,(n.reads_eq p w).1.lt_trans (h'.le_trans (n.reads_eq p v).2)⟩
    rintro ⟨a,b,q⟩
    exact ⟨_,_,_,_,p _ a,p _ b,(codedLT_iff _ _).mpr q⟩
  intro D X Γ x y a b
  obtain ⟨F,q⟩ := positive_family B t (n.atPoint_def D)
  refine (B.edge_def (Term.const F) a b).congr fun z => (q _ _).trans ?_
  constructor
  · rintro ⟨d,e,w,h⟩
    let A : Height B := ⟨d,e,n.legit w⟩
    obtain ⟨v,l⟩ := (codedPoint_iff A D _).mp h
    exact ⟨⟨_,_,w⟩,v,(n.reads_eq p w).trans l⟩
  rintro ⟨d,e,h⟩
  exact ⟨_,_,p _ d,(codedPoint_iff _ _ _).mpr ⟨e,h⟩⟩

def Presents (K : M.R → M.F → M.F → Prop) (D : Height B) :=
  ∃ x, ∃ A : Height B, Reads K x A ∧ Eqv A D

theorem point_bound (n : Names B r K) (t : LevelCA M (r+1)) :
    ∃ D : Height B, ∀ A : Height B, (∀ i, A.has i → Presents K (A.cut i)) → Le A D := by
  obtain ⟨V,p⟩ := n.representatives
  obtain ⟨D,h⟩ := (n.indexed t p).bound t
  refine ⟨D,?_⟩
  intro A q
  apply h
  intro i a
  obtain ⟨x,W,u,e⟩ := q i a
  have w : active K x := ⟨_,_,u⟩
  exact ⟨x,w,(n.single (A:=V x) (D:=W) (p x w) u).trans e⟩

theorem missing_type (n : Names B r K) (t : LevelCA M (r+1)) :
    ∃ D : Height B, ¬ Presents K D := by
  obtain ⟨V,p⟩ := n.representatives
  by_contra! a
  apply (n.indexed t p).no_enumeration t
  intro D
  obtain ⟨x,W,u,e⟩ := a D
  have w : active K x := ⟨_,_,u⟩
  exact ⟨x,w,(n.single (A:=V x) (D:=W) (p x w) u).trans e⟩

/-- Every represented value has a common strict bound when its
predecessors are represented too. This uses no uniform choice of
representatives in the object theory. -/
theorem bounded (n : Names B r K) (t : LevelCA M (r+1))
    (down : ∀ A : Height B, Presents K A → ∀ i, A.has i → Presents K (A.cut i)) :
    ∃ D : Height B, ∀ A : Height B, Presents K A → Lt A D := by
  obtain ⟨D,h⟩ := n.missing_type t
  refine ⟨D,?_⟩
  rintro A a
  rcases trichotomy t A D with l|l|l
  · exact l
  · obtain ⟨x,W,r,u⟩ := a
    exact (h ⟨x,W,r,u.trans l⟩).elim
  obtain ⟨i,p,q⟩ := lt_iff_cut.mp l
  obtain ⟨x,W,u,v⟩ := down _ a i p
  exact (h ⟨x,W,u,v.trans q.symm⟩).elim

#print axioms indexed
#print axioms missing_type
#print axioms bounded
end Names
end GapStudy.ThreeSort.Local.Height
