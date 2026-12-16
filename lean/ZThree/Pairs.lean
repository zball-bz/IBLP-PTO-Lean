import ZThree.Operations

/-! Common bounds, ordinary pairs, unions, and relative differences
inside the interpreted universe. The explicit successor bounds allow
the same operations inside any limit section. -/
namespace GapStudy.ThreeSort.Local
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {S : Space D}
    {x y z v : Obj D}
noncomputable section

namespace Obj

def level (S : Space D) :=
  (carrier S (Adequate.basis _ (by decide))).choose

theorem level_in (S : Space D) : Inside S.next (level S) :=
  (carrier S (Adequate.basis _ (by decide))).choose_spec.1

theorem mem_level (S : Space D) (x : Obj D) : mem x (level S) ↔ Inside S x :=
  (carrier S (Adequate.basis _ (by decide))).choose_spec.2 x

theorem level_out (S : Space D) : ¬ Inside S (level S) :=
  fun q => irrefl _ (earlier ((mem_level _ _).mpr q))

theorem occupied (D : Basis M) [Adequate D] : Nonempty (Obj D) := by
  obtain ⟨H,_⟩ := Height.empty D.B
  exact ⟨level (ofHeight D H)⟩

theorem form_pair (a : Inside S x) (b : Inside S y) :
    ∃ u, Inside S.next u ∧ Double u x y := by
  obtain ⟨u,d,h⟩ := realize (p:=Clause.two) (Adequate.basis _ (by decide)) a b
  refine ⟨u,d,fun z => (h _).trans ?_⟩
  simp (disch:=decide) only [Clause.two,on_or,On,values,if_true,if_false,reduceCtorEq,
    one_ne_zero,OfNat.ofNat_ne_zero]
  exact and_iff_right_of_imp fun e => e.elim (fun k => k.symm ▸ a) (fun k => k.symm ▸ b)

theorem exists_dbl (x y : Obj D) : ∃ u, Double u x y := by
  obtain ⟨_,a,b⟩ := two x y
  obtain ⟨_,_,q⟩ := form_pair a b
  exact ⟨_,q⟩

def dbl (x y : Obj D) := (exists_dbl x y).choose

theorem mem_dbl (z x y : Obj D) : mem z (dbl x y) ↔ z=x ∨ z=y :=
  (exists_dbl x y).choose_spec z

theorem dbl_eq (x y z : Obj D) : Double z x y ↔ z=dbl x y :=
  ⟨fun h => extensional fun _ => (h _).trans (mem_dbl _ _ _).symm,
    fun e => e.symm ▸ (exists_dbl x y).choose_spec⟩

theorem Inside.dbl_next (a : Inside S x) (b : Inside S y) : Inside S.next (dbl x y) := by
  obtain ⟨z,l,d⟩ := form_pair a b
  exact (dbl_eq _ _ _).mp d ▸ l

def pair (x y : Obj D) := dbl (dbl x x) (dbl x y)

theorem pair_ok (x y : Obj D) : Pair (pair x y) x y :=
  ⟨_,_,fun _ => mem_dbl _ _ _,fun _ => mem_dbl _ _ _,fun _ => mem_dbl _ _ _⟩

theorem pair_iff (x y z : Obj D) : Pair z x y ↔ z = pair x y := by
  constructor
  · rintro ⟨_,_,l,r,s⟩
    rw [(dbl_eq _ _ _).mp l,(dbl_eq _ _ _).mp r] at s
    exact (dbl_eq _ _ _).mp s
  rintro rfl
  exact pair_ok x y

theorem pair_injective {a b : Obj D} (h : pair x y = pair a b) : x=a ∧ y=b :=
  (pair_ok _ _).injective ((pair_iff _ _ _).mpr h)

theorem Inside.pair_next (a : Inside S x) (b : Inside S y) :
    Inside S.next.next (Obj.pair x y) :=
  (a.dbl_next a).dbl_next (a.dbl_next b)

theorem entry_iff (g x y : Obj D) : Entry g x y ↔ mem (pair x y) g := by
  refine ⟨?_,fun h => ⟨_,h,pair_ok _ _⟩⟩
  rintro ⟨_,m,l⟩
  exact (pair_iff _ _ _).mp l ▸ m

theorem form_union (a : Inside S x) :
    ∃ u, Inside S.next u ∧ ∀ z, mem z u ↔ ∃ y, mem y x ∧ mem z y := by
  obtain ⟨u,d,h⟩ := realize (p:=Clause.union) (Adequate.basis _ (by decide)) a a
  refine ⟨u,d,fun z => (h _).trans ?_⟩
  simp only [Clause.union,On,update_self,update_of_ne (by decide : (1:ℕ)≠3),
    update_of_ne (by decide : (0:ℕ)≠3)]
  change (Inside S z ∧ ∃ y, Inside S y ∧ mem y x ∧ mem z y) ↔ _
  exact ⟨fun ⟨_,y,_,m,t⟩ => ⟨y,m,t⟩,
    fun ⟨y,m,t⟩ => ⟨(a.down m).down t,y,a.down m,m,t⟩⟩

theorem exists_union (x : Obj D) : ∃ u, ∀ z, mem z u ↔ ∃ y, mem y x ∧ mem z y := by
  obtain ⟨S,a,rfl⟩ := rep x
  obtain ⟨y,_,t⟩ := form_union (S:=S) (x:=place S a) ⟨_,rfl⟩
  exact ⟨y,t⟩

def union (x : Obj D) := (exists_union x).choose
theorem mem_union (z x : Obj D) : mem z (union x) ↔ ∃ y, mem y x ∧ mem z y :=
  (exists_union x).choose_spec z

theorem Inside.union_next (a : Inside S x) : Inside S.next (union x) := by
  obtain ⟨u,d,h⟩ := form_union a
  have e : u=union x := extensional fun z => (h z).trans (mem_union _ _).symm
  exact e ▸ d

theorem form_minus (a : Inside S x) (b : Inside S y) :
    ∃ u, Inside S.next u ∧ ∀ z, mem z u ↔ mem z x ∧ ¬ mem z y := by
  obtain ⟨u,d,h⟩ := realize (p:=Clause.minus) (Adequate.basis _ (by decide)) a b
  exact ⟨u,d,fun z => (h _).trans
    ⟨fun q => q.2,fun q => ⟨a.down q.1,q⟩⟩⟩

theorem exists_minus (x y : Obj D) : ∃ u, ∀ z, mem z u ↔ mem z x ∧ ¬mem z y := by
  obtain ⟨_,a,b⟩ := two x y
  obtain ⟨u,_,h⟩ := form_minus a b
  exact ⟨u,h⟩

def minus (x y : Obj D) := (exists_minus x y).choose

theorem mem_minus (z x y : Obj D) : mem z (minus x y) ↔ mem z x ∧ ¬ mem z y :=
  (exists_minus x y).choose_spec z

end Obj
end
#print axioms Obj.exists_dbl
#print axioms Obj.exists_minus
end GapStudy.ThreeSort.Local
