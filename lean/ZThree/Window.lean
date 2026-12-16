import ZThree.InsideOps

/-! Columns and separation with an explicit limit on the stages
needed for constructing the output. -/
namespace GapStudy.ThreeSort.Local.Obj.Window
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {S : Space D}
    {a b x y : Obj D} {f g : Obj D → Obj D} {P Q : Obj D → Prop}

def Col (S : Space D) (a : Obj D) (f : Obj D → Obj D) :=
  ∃ r, Inside S r ∧ ∀ x y, mem (pair x y) r ↔ mem x a ∧ f x=y

def Cut (S : Space D) (a : Obj D) (P : Obj D → Prop) :=
  ∃ r, Inside S r ∧ ∀ x, mem x r ↔ mem x a ∧ P x

theorem Col.id (l : Limit S) (h : Inside S a) : Col S a id := by
  obtain ⟨r,p,e⟩ := local_id l h
  refine ⟨r,p,fun x y => (e _).trans ⟨?_,fun ⟨t,q⟩ => ⟨x,t,by rw [←q];rfl⟩⟩⟩
  rintro ⟨_,t,v⟩
  obtain ⟨rfl,e⟩ := pair_injective v
  exact ⟨t,e.symm⟩

theorem Col.const (l : Limit S) (h : Inside S a) (k : Inside S x) :
    Col S a (fun _ => x) := by
  refine ⟨product a (dbl x x),in_product l h (in_double l k k),
    fun u v => (pair_mem_product _ _ _ _).trans ?_⟩
  rw [mem_dbl,or_self]
  exact and_congr Iff.rfl eq_comm

theorem Col.comp (l : Limit S) (h : Col S a f) (w : Col S b g)
    (m : ∀ x, mem x b → mem (g x) a) : Col S b (f ∘ g) := by
  obtain ⟨r,p,s⟩ := h
  obtain ⟨t,c,u⟩ := w
  obtain ⟨q,d,k⟩ := local_comp l c p
  refine ⟨q,d,fun x y => (k _).trans ?_⟩
  constructor
  · rintro ⟨z,i,j,a,p,e⟩
    obtain ⟨rfl,rfl⟩ := pair_injective e
    obtain ⟨b,rfl⟩ := (u _ _).mp a
    exact ⟨b,((s _ _).mp p).2⟩
  rintro ⟨d,e⟩
  exact ⟨x,g x,y,(u _ _).mpr ⟨d,rfl⟩,(s _ _).mpr ⟨m _ d,e⟩,rfl⟩

theorem Col.project (l : Limit S) (s : Bool) (h : Inside S a) (k : Inside S b) :
    Col S (product a b) (read s) := by
  obtain ⟨r,m,e⟩ := local_proj l s h k
  refine ⟨r,m,fun x y => (e _).trans ?_⟩
  constructor
  · rintro ⟨i,j,p,q,u⟩
    obtain ⟨rfl,rfl⟩ := pair_injective u
    exact ⟨(pair_mem_product _ _ _ _).mpr ⟨p,q⟩,read_pair _ _ _⟩
  rintro ⟨m,rfl⟩
  obtain ⟨i,j,p,q,rfl⟩ := (mem_product _ _ _).mp m
  exact ⟨_,_,p,q,by rw [read_pair]⟩

theorem Col.up (l : Limit S) (h : Col S a f) (p : Inside S a) (q : Inside S b) :
    Col S (product a b) (f ∘ read true) := by
  refine h.comp l (Col.project l true p q) ?_
  intro z m
  obtain ⟨i,j,p,q,rfl⟩ := (mem_product _ _ _).mp m
  rw [read_pair]
  exact p

theorem Col.bound (l : Limit S) (h : Col S a f) :
    ∃ b, Inside S b ∧ ∀ x, mem x a → ∀ y, before y (f x) → mem y b := by
  obtain ⟨r,p,e⟩ := h
  obtain ⟨T,u,v⟩ := earlier_stage l p
  refine ⟨level T,level_lower u,?_⟩
  intro x m y n
  have w := (v.down ((e _ _).mpr ⟨m,rfl⟩)).pair (pair_ok _ _)
  exact (mem_level _ _).mpr (w.2.before n)

theorem Col.test (l : Limit S) {R : Obj D → Obj D → Prop}
    (p : Atom D R) (h : Col S a f) (w : Col S a g) :
    Cut S a (fun i => R (f i) (g i)) := by
  obtain ⟨r,c,s⟩ := h
  obtain ⟨t,d,u⟩ := w
  obtain ⟨q,m,k⟩ := local_test l c d p
  refine ⟨q,m,fun x => (k _).trans ?_⟩
  constructor
  · rintro ⟨i,j,b,c,e⟩
    obtain ⟨d,rfl⟩ := (s x i).mp b
    obtain ⟨_,rfl⟩ := (u x j).mp c
    exact ⟨d,e⟩
  rintro ⟨m,h⟩
  exact ⟨_,_,(s _ _).mpr ⟨m,rfl⟩,(u _ _).mpr ⟨m,rfl⟩,h⟩

theorem Cut.neg (l : Limit S) (u : Inside S a) (p : Cut S a P) :
    Cut S a (fun x => ¬ P x) := by
  obtain ⟨r,m,h⟩ := p
  exact ⟨minus a r,in_minus l u m,fun x => (mem_minus x _ _).trans (by rw [h];tauto)⟩

theorem Cut.and (l : Limit S) (u : Inside S a) (p : Cut S a P) (q : Cut S a Q) :
    Cut S a (fun x => P x ∧ Q x) := by
  obtain ⟨r,m,h⟩ := p
  obtain ⟨t,n,w⟩ := q.neg l u
  exact ⟨minus r t,in_minus l m n,fun x => (mem_minus x _ _).trans (by rw [h,w];tauto)⟩

omit [Adequate D] in
theorem Cut.congr (p : Cut S a P) (e : ∀ x, mem x a → (P x ↔ Q x)) : Cut S a Q := by
  obtain ⟨r,m,t⟩ := p
  exact ⟨r,m,fun x => (t x).trans (and_congr_right fun h => e x h)⟩

theorem Cut.project (l : Limit S) {R : Obj D → Obj D → Prop}
    (h : Cut S (product a b) (fun z => R (read true z) (read false z))) :
    Cut S a (fun x => ∃ y, mem y b ∧ R x y) := by
  obtain ⟨r,m,t⟩ := h
  refine ⟨domain r,in_domain l m,fun x => (mem_domain x r).trans ?_⟩
  simp only [t,pair_mem_product,read_pair,coord,if_true,Bool.false_eq_true,if_false]
  exact ⟨fun ⟨y,⟨d,e⟩,v⟩ => ⟨d,y,e,v⟩,
    fun ⟨p,y,q,m⟩ => ⟨y,⟨p,q⟩,m⟩⟩

#print axioms Col.bound
#print axioms Cut.project
end GapStudy.ThreeSort.Local.Obj.Window
