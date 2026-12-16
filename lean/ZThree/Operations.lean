import ZThree.Closure

/-!
A finite basis for the cumulative hierarchy. Operations with two
input sets suffice, including projection and extension of graphs.
Formulas are in the first-order language of a single stage.
-/
namespace GapStudy.ThreeSort.Local
open Function OmegaY.PTO.Gap.Thin
variable {M : Model} {D : Basis M} {S : Space D} {x y z : Obj D}

namespace Clause
def dbl (z x y : ℕ) : Clause :=
  let i := z+x+y+1
  all i (iff (.mem i z) (or (.eq i x) (.eq i y)))

def pair (z x y : ℕ) : Clause :=
  let i := z+x+y+1
  let j := i+1
  ex i (ex j (.and (dbl i x x) (.and (dbl j x y) (dbl z i j))))

def entry (g x y : ℕ) : Clause :=
  let i := g+x+y+1
  ex i (.and (.mem i g) (pair i x y))

def trans (i : ℕ) : Clause :=
  all (i+1) (imp (.mem (i+1) i) (all (i+2) (imp (.mem (i+2) (i+1)) (.mem (i+2) i))))
def ordinal (i : ℕ) : Clause :=
  .and (trans i) (all (i+1) (imp (.mem (i+1) i) (trans (i+1))))

def whole : Clause := .eq 0 0
def ordinals : Clause := ordinal 0
def two : Clause := or (.eq 0 1) (.eq 0 2)
def union : Clause := .ex 3 (.and (.mem 3 1) (.mem 0 3))
def minus : Clause := .and (.mem 0 1) (.neg (.mem 0 2))
def product : Clause := .ex 3 (.ex 4 (.and (.mem 3 1) (.and (.mem 4 2) (pair 0 3 4))))
def domain : Clause := .ex 3 (entry 1 0 3)
def identity : Clause := .ex 3 (.and (.mem 3 1) (pair 0 3 3))
def fst : Clause := .ex 3 (.ex 4 (.ex 5 (.and (.mem 3 1) (.and (.mem 4 2)
  (.and (pair 5 3 4) (pair 0 5 3))))))
def snd : Clause := .ex 3 (.ex 4 (.ex 5 (.and (.mem 3 1) (.and (.mem 4 2)
  (.and (pair 5 3 4) (pair 0 5 4))))))
def composite : Clause := .ex 3 (.ex 4 (.ex 5 (.and (entry 1 3 4)
  (.and (entry 2 4 5) (pair 0 3 5)))))
def atom (f : ℕ → ℕ → Clause) : Clause :=
  .ex 3 (.ex 4 (.and (entry 1 0 3) (.and (entry 2 0 4) (f 3 4))))

def basis : List Clause :=
  [whole,ordinals,two,union,minus,product,domain,identity,fst,snd,composite,
   atom eq,atom mem,atom earlier]

end Clause

class Adequate (D : Basis M) : Prop where
  basis : ∀ p ∈ Clause.basis, p ∈ D.ops

def canonical (B : Alphabet M) (t : LevelCA M 1) : Basis M := ⟨B,t,Clause.basis⟩
instance (B : Alphabet M) (t : LevelCA M 1) : Adequate (canonical B t) := ⟨fun _ h => h⟩

namespace Obj
def relation (D : Basis M) (_i : ℕ) (x y : Obj D) := mem x y
abbrev Double (w x y : Obj D) := Graph.Double (relation D) w x y
abbrev Pair (w x y : Obj D) := Graph.Pair (relation D) w x y
abbrev Entry (g x y : Obj D) := Graph.Entry (relation D) g x y
abbrev Trans (x : Obj D) := Head.Trans (relation D) x
abbrev Ordinal (x : Obj D) := Head.Ord (relation D) x

variable {σ : ℕ → Obj D}

theorem on_all (i : ℕ) (p : Clause) :
    On S σ (Clause.all i p) ↔ ∀ x, Inside S x → On S (update σ i x) p := by
  simp [Clause.all,On]

theorem on_imp (p q : Clause) :
    On S σ (p.imp q) ↔ (On S σ p → On S σ q) := by simp [Clause.imp,On]

theorem on_or (p q : Clause) :
    On S σ (p.or q) ↔ (On S σ p ∨ On S σ q) := by simp [Clause.or,On];tauto

theorem on_iff (p q : Clause) :
    On S σ (p.iff q) ↔ (On S σ p ↔ On S σ q) := by
  rw [Clause.iff,On,on_imp,on_imp]
  exact iff_iff_implies_and_implies.symm

theorem Inside.double (h : Inside S z) (d : Double z x y) : Inside S x ∧ Inside S y :=
  ⟨h.down ((d _).mpr (.inl rfl)),h.down ((d _).mpr (.inr rfl))⟩

theorem Inside.pair (h : Inside S z) (p : Pair z x y) : Inside S x ∧ Inside S y := by
  obtain ⟨_,_,_,b,c⟩ := p
  exact (h.double c).2.double b

theorem Inside.entry {g : Obj D} (h : Inside S g) (e : Entry g x y) : Inside S x ∧ Inside S y := by
  obtain ⟨_,m,p⟩ := e
  exact (h.down m).pair p

theorem on_dbl (z x y : ℕ) :
    On S σ (Clause.dbl z x y) ↔
    ∀ u, Inside S u → (mem u (σ z) ↔ u=σ x ∨ u=σ y) := by
  simp (disch:=omega) only [Clause.dbl,on_all,on_iff,on_or,On,update_self,update_of_ne]

theorem double_iff (p : Inside S z) (q : Inside S x) (r : Inside S y) :
    (∀ u, Inside S u → (mem u z ↔ u=x ∨ u=y)) ↔ Double z x y := by
  refine ⟨?_,fun h u _ => h u⟩
  intro h u
  by_cases a : Inside S u
  · exact h u a
  exact iff_of_false (fun w => a (p.down w))
    (fun e => a (e.elim (fun l => l.symm ▸ q) (fun l => l.symm ▸ r)))

theorem on_pair (z x y : ℕ) (p : Inside S (σ z)) (q : Inside S (σ x)) (r : Inside S (σ y)) :
    On S σ (Clause.pair z x y) ↔ Pair (σ z) (σ x) (σ y) := by
  simp (disch:=omega) only [Clause.pair,On,on_dbl,update_self,update_of_ne]
  constructor
  · rintro ⟨a,h,b,l,t,u,v⟩
    exact ⟨a,b,(double_iff h q q).mp t,(double_iff l q r).mp u,(double_iff p h l).mp v⟩
  rintro ⟨a,b,h,l,t⟩
  obtain ⟨u,v⟩ := p.double t
  exact ⟨a,u,b,v,(double_iff u q q).mpr h,(double_iff v q r).mpr l,(double_iff p u v).mpr t⟩

theorem on_entry (g x y : ℕ) (p : Inside S (σ g)) (q : Inside S (σ x)) (r : Inside S (σ y)) :
    On S σ (Clause.entry g x y) ↔ Entry (σ g) (σ x) (σ y) := by
  rw [Clause.entry,On]
  have h (t : Obj D) (l : Inside S t) :
      On S (update σ (g+x+y+1) t) (Clause.pair (g+x+y+1) x y) ↔ Pair t (σ x) (σ y) := by
    rw [on_pair _ _ _ (by simpa using l) (by rw [update_of_ne (by omega)];exact q)
      (by rw [update_of_ne (by omega)];exact r)]
    simp (disch:=omega) [update_of_ne]
  simp (disch:=omega) only [On,update_self,update_of_ne]
  constructor
  · rintro ⟨t,l,m,v⟩
    exact ⟨_,m,(h t l).mp v⟩
  rintro ⟨t,m,v⟩
  exact ⟨t,p.down m,m,(h t (p.down m)).mpr v⟩

#print axioms on_pair
#print axioms on_entry
end Obj
end GapStudy.ThreeSort.Local
