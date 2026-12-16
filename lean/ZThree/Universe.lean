import ZThree.Spaces

/-!
The interpreted class as a quotient of the directed system of
initial embeddings. Equality is verified at any common height.
-/
namespace GapStudy.ThreeSort.Local
open Function Space
variable {M : Model} {D : Basis M}

structure Name (D : Basis M) where
  stage : Space D
  label : stage.Label

namespace Name
variable {x y z : Name D} {S T : Space D}

def Same (x y : Name D) :=
  ∃ U : Space D, ∃ h : x.stage ≤ U, ∃ k : y.stage ≤ U, move h x.label = move k y.label

theorem Same.refl (x : Name D) : Same x x :=
  ⟨_,Space.le_refl _,Space.le_refl _,rfl⟩

theorem Same.symm (p : Same x y) : Same y x := by
  obtain ⟨U,h,k,e⟩ := p
  exact ⟨U,k,h,e.symm⟩

theorem Same.compare (p : Same x y) (h : x.stage ≤ S) (k : y.stage ≤ S) :
    move h x.label = move k y.label := by
  obtain ⟨T,u,v,r⟩ := p
  obtain ⟨U,a,b⟩ := Space.common S T
  apply move_inj a
  rw [←move_comp,←move_comp,move_comp u b,move_comp v b,r]

theorem Same.trans (p : Same x y) (q : Same y z) : Same x z := by
  obtain ⟨T,a,b⟩ := Space.common x.stage y.stage
  obtain ⟨U,c,d⟩ := Space.common T z.stage
  have h := Space.le_trans a c
  have k := Space.le_trans b c
  exact ⟨U,h,d,(p.compare h k).trans (q.compare k d)⟩

def relation (D : Basis M) : Setoid (Name D) :=
  ⟨Same,⟨Same.refl,Same.symm,Same.trans⟩⟩

end Name

def Obj (D : Basis M) := Quotient (Name.relation D)

namespace Obj
variable {S T U : Space D} {x y z : Obj D}

def place (S : Space D) (a : S.Label) : Obj D := Quotient.mk _ ⟨S,a⟩

theorem rep (x : Obj D) : ∃ S, ∃ a : S.Label, place S a = x := by
  obtain ⟨⟨S,a⟩,e⟩ := Quotient.exists_rep x
  exact ⟨S,a,e⟩

theorem place_eq {a : S.Label} {b : T.Label} :
    place S a=place T b ↔ Name.Same ⟨S,a⟩ ⟨T,b⟩ := Quotient.eq

theorem place_injective (S : Space D) : Injective (place S) := by
  intro a b e
  exact move_inj (Space.le_refl S)
    ((place_eq.mp e).compare (Space.le_refl S) (Space.le_refl S))

theorem place_move (h : S ≤ T) (a : S.Label) : place T (move h a) = place S a :=
  place_eq.mpr ⟨T,Space.le_refl T,h,move_id _⟩

def Inside (S : Space D) (x : Obj D) := ∃ a, place S a = x

theorem Inside.up (a : Inside S x) (h : S ≤ T) : Inside T x := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨_,place_move h i⟩

theorem extend (S : Space D) (x : Obj D) : ∃ T, S ≤ T ∧ Inside T x := by
  obtain ⟨A,a,rfl⟩ := rep x
  obtain ⟨T,h,k⟩ := Space.common S A
  exact ⟨T,h,_,place_move k a⟩

theorem two (x y : Obj D) : ∃ S, Inside S x ∧ Inside S y := by
  obtain ⟨T,a,rfl⟩ := rep x
  obtain ⟨S,h,k⟩ := extend T y
  exact ⟨S,⟨_,place_move h a⟩,k⟩

theorem three (x y z : Obj D) : ∃ S, Inside S x ∧ Inside S y ∧ Inside S z := by
  obtain ⟨T,h,k⟩ := two x y
  obtain ⟨S,l,a⟩ := extend T z
  exact ⟨S,h.up l,k.up l,a⟩

def mem (x y : Obj D) :=
  ∃ S, ∃ a b : S.Label, place S a=x ∧ place S b=y ∧ S.model.mem a.val b.val

def before (x y : Obj D) :=
  ∃ S, ∃ a b : S.Label, place S a=x ∧ place S b=y ∧ S.model.lt a.val b.val

theorem mem_at (a b : S.Label) :
    mem (place S a) (place S b) ↔ S.model.mem a.val b.val := by
  refine ⟨?_,fun h => ⟨_,_,_,rfl,rfl,h⟩⟩
  rintro ⟨T,x,y,h,k,p⟩
  obtain ⟨U,t,s⟩ := Space.common T S
  have g := (move_mem t x y).mpr p
  have u : move t x = move s a := (place_eq.mp h).compare t s
  have v : move t y = move s b := (place_eq.mp k).compare t s
  rw [u,v] at g
  exact (move_mem s _ _).mp g

theorem before_at (a b : S.Label) :
    before (place S a) (place S b) ↔ S.model.lt a.val b.val := by
  refine ⟨?_,fun h => ⟨_,_,_,rfl,rfl,h⟩⟩
  rintro ⟨T,x,y,h,k,p⟩
  obtain ⟨U,t,s⟩ := Space.common T S
  have g := (move_lt t x y).mpr p
  have u : move t x = move s a := (place_eq.mp h).compare t s
  have v : move t y = move s b := (place_eq.mp k).compare t s
  rw [u,v] at g
  exact (move_lt s _ _).mp g

theorem earlier (p : mem x y) : before x y := by
  obtain ⟨S,a,b,rfl,rfl,h⟩ := p
  exact (before_at _ _).mpr (S.good.bound _ _ h).2.2

theorem Inside.before (a : Inside S y) (p : before x y) : Inside S x := by
  obtain ⟨v,rfl⟩ := a
  obtain ⟨T,h,⟨t,rfl⟩⟩ := extend S x
  rw [←place_move h v] at p
  obtain ⟨x,rfl⟩ := move_down h v t ((before_at _ _).mp p)
  exact ⟨_,(place_move h x).symm⟩

theorem Inside.down (a : Inside S y) (p : mem x y) : Inside S x := a.before (earlier p)

theorem extensional (e : ∀ z, mem z x ↔ mem z y) : x=y := by
  obtain ⟨S,⟨a,rfl⟩,⟨b,rfl⟩⟩ := two x y
  refine congrArg (place S) (Subtype.ext (S.good.ext _ _ a.property b.property ?_))
  intro z
  by_cases p : S.model.has z
  · let c : S.Label := ⟨z,p⟩
    exact (mem_at c a).symm.trans ((e _).trans (mem_at c b))
  exact iff_of_false (fun h => p (S.good.bound _ _ h).1) (fun h => p (S.good.bound _ _ h).1)

theorem irrefl (x : Obj D) : ¬before x x := by
  obtain ⟨S,a,rfl⟩ := rep x
  exact fun e => S.good.linear.irrefl _ a.property ((before_at _ _).mp e)

theorem trans (h : before x y) (k : before y z) : before x z := by
  obtain ⟨S,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := three x y z
  exact (before_at _ _).mpr (S.good.linear.trans _ _ _ a.property b.property c.property
    ((before_at _ _).mp h) ((before_at _ _).mp k))

theorem tri (x y : Obj D) : before x y ∨ x=y ∨ before y x := by
  obtain ⟨S,⟨a,rfl⟩,⟨b,rfl⟩⟩ := two x y
  rw [before_at,before_at,(place_injective S).eq_iff]
  exact (S.good.linear.tri _ _ a.property b.property).imp_right
    (fun e => e.imp_left Subtype.ext)

#print axioms place_eq
#print axioms mem_at
#print axioms Inside.down
#print axioms extensional
end Obj
end GapStudy.ThreeSort.Local
