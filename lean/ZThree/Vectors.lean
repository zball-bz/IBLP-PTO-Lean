import ZThree.Composite

/-!
A vector of parameters over an internal index set is represented
coordinatewise by graphs. Tuples need not have external encodings.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {a b x y v : Obj D}
  {f g : Obj D → Obj D} {P Q : Obj D → Prop}
noncomputable section

def Column (a : Obj D) (f : Obj D → Obj D) :=
  ∃ r, ∀ x y, mem (pair x y) r ↔ mem x a ∧ f x=y

def Filtered (a : Obj D) (P : Obj D → Prop) :=
  ∃ r, ∀ x, mem x r ↔ mem x a ∧ P x

theorem Column.id (a : Obj D) : Column a id := by
  obtain ⟨r,e⟩ := identity a
  refine ⟨r,fun x y => (e _).trans ⟨?_,fun ⟨t,q⟩ => ⟨x,t,by rw [←q];rfl⟩⟩⟩
  rintro ⟨_,t,p⟩
  obtain ⟨rfl,e⟩ := pair_injective p
  exact ⟨t,e.symm⟩

theorem Column.const (a x : Obj D) : Column a (fun _ => x) := by
  refine ⟨product a (dbl x x),fun u v => (pair_mem_product _ _ _ _).trans ?_⟩
  rw [mem_dbl,or_self]
  exact and_congr Iff.rfl eq_comm

theorem Column.comp (h : Column a f) (l : Column b g)
    (m : ∀ x, mem x b → mem (g x) a) : Column b (f ∘ g) := by
  obtain ⟨r,s⟩ := h
  obtain ⟨t,u⟩ := l
  obtain ⟨q,k⟩ := composite t r
  refine ⟨q,fun x y => (k _).trans ?_⟩
  constructor
  · rintro ⟨z,i,j,a,p,e⟩
    obtain ⟨rfl,rfl⟩ := pair_injective e
    obtain ⟨b,rfl⟩ := (u _ _).mp a
    exact ⟨b,((s _ _).mp p).2⟩
  rintro ⟨d,e⟩
  exact ⟨x,g x,y,(u _ _).mpr ⟨d,rfl⟩,(s _ _).mpr ⟨m _ d,e⟩,rfl⟩

def read (s : Bool) (w : Obj D) : Obj D := by
  classical
  exact if h : ∃ x y, w=pair x y then coord s h.choose h.choose_spec.choose else w

theorem read_pair (s : Bool) (x y : Obj D) : read s (pair x y) = coord s x y := by
  have h : ∃ u v, pair x y = pair u v := ⟨_,_,rfl⟩
  rw [read,dif_pos h]
  have e := pair_injective h.choose_spec.choose_spec
  exact congrArg₂ (coord s) e.1.symm e.2.symm

theorem Column.project (s : Bool) (a b : Obj D) : Column (product a b) (read s) := by
  obtain ⟨r,e⟩ := projection s a b
  refine ⟨r,fun x y => (e _).trans ?_⟩
  constructor
  · rintro ⟨i,j,p,q,l⟩
    obtain ⟨rfl,rfl⟩ := pair_injective l
    exact ⟨(pair_mem_product _ _ _ _).mpr ⟨p,q⟩,read_pair _ _ _⟩
  rintro ⟨m,rfl⟩
  obtain ⟨i,j,p,q,rfl⟩ := (mem_product _ _ _).mp m
  exact ⟨_,_,p,q,by rw [read_pair]⟩

theorem Column.up (h : Column a f) (b : Obj D) : Column (product a b) (f ∘ read true) := by
  refine h.comp (Column.project true a b) ?_
  intro z m
  obtain ⟨i,j,p,q,rfl⟩ := (mem_product _ _ _).mp m
  rw [read_pair]
  exact p

theorem Column.range (h : Column a f) :
    ∃ b, ∀ i, mem i a → ∀ x, mem x (f i) → mem x b := by
  obtain ⟨r,e⟩ := h
  refine ⟨union (union (union r)),?_⟩
  intro i m x p
  have g := (e i _).mpr ⟨m,rfl⟩
  have child : mem (dbl i (f i)) (union r) :=
    (mem_union _ _).mpr ⟨_,g,(mem_dbl _ _ _).mpr (.inr rfl)⟩
  exact (mem_union _ _).mpr ⟨_,(mem_union _ _).mpr
    ⟨_,child,(mem_dbl _ _ _).mpr (.inr rfl)⟩,p⟩

theorem Column.test {R : Obj D → Obj D → Prop} (p : Atom D R) (h : Column a f) (l : Column a g) :
    Filtered a (fun i => R (f i) (g i)) := by
  obtain ⟨r,s⟩ := h
  obtain ⟨t,u⟩ := l
  obtain ⟨q,k⟩ := Obj.test p r t
  refine ⟨q,fun x => (k _).trans ?_⟩
  constructor
  · rintro ⟨i,j,b,c,e⟩
    obtain ⟨d,rfl⟩ := (s x i).mp b
    obtain ⟨_,rfl⟩ := (u x j).mp c
    exact ⟨d,e⟩
  rintro ⟨m,h⟩
  exact ⟨_,_,(s _ _).mpr ⟨m,rfl⟩,(u _ _).mpr ⟨m,rfl⟩,h⟩

theorem Filtered.neg (p : Filtered a P) : Filtered a (fun x => ¬ P x) := by
  obtain ⟨r,h⟩ := p
  exact ⟨minus a r,fun x => (mem_minus x _ _).trans (by rw [h];tauto)⟩

theorem Filtered.and (p : Filtered a P) (q : Filtered a Q) :
    Filtered a (fun x => P x ∧ Q x) := by
  obtain ⟨r,h⟩ := p
  obtain ⟨t,w⟩ := q.neg
  exact ⟨minus r t,fun x => (mem_minus x _ _).trans (by rw [h,w];tauto)⟩

omit [Adequate D] in
theorem Filtered.congr (p : Filtered a P) (e : ∀ x, mem x a → (P x ↔ Q x)) :
    Filtered a Q := by
  obtain ⟨r,t⟩ := p
  exact ⟨r,fun x => (t x).trans (and_congr_right fun h => e x h)⟩

theorem Filtered.project {S : Obj D → Obj D → Prop}
    (h : Filtered (product a b) (fun z => S (read true z) (read false z))) :
    Filtered a (fun x => ∃ y, mem y b ∧ S x y) := by
  obtain ⟨r,t⟩ := h
  refine ⟨domain r,fun x => (mem_domain x r).trans ?_⟩
  simp only [t,pair_mem_product,read_pair,coord,if_true,Bool.false_eq_true,if_false]
  exact ⟨fun ⟨y,⟨p,q⟩,m⟩ => ⟨p,y,q,m⟩,fun ⟨p,y,q,m⟩ => ⟨y,⟨p,q⟩,m⟩⟩

end
#print axioms Column.comp
#print axioms Column.test
#print axioms Filtered.project
end GapStudy.ThreeSort.Local.Obj
