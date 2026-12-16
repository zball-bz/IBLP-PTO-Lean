import GapNext.LabelsChoice

/-! A diagram of actual names determines all required equality, relation and satisfaction bits. Only the finitely many relation indices appearing in the formulas need a meaning. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N U : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {V : ℕ → U → U → Prop} {Y : N → U} {σ τ : ℕ → N}
  {e r x y z t a b m n : N} {i j k l : ℕ} {p q : Formula} {C : Schema}


def sym : Formula → ℕ
  | .rel i _ _ => i
  | _ => 0

def diagram (C : Schema) (R : Raw W) (V : ℕ → U → U → Prop) (Y : N → U) (n : N) :=
  (∃ x y, eqLoc R x y=n ∧ Y x=Y y) ∨
  (∃ p∈C.nodes, ∃ x y, relLoc R (Numeric.num R (sym p)) x y=n ∧ V (sym p) (Y x) (Y y)) ∨
  ∃ p∈C.nodes, ∃ i, C.loc R p (coord R i)=n ∧ Test.At V p (Y ∘ coord R i)

namespace Arithmetic
variable (A : Arithmetic R) (C : Schema) (V : ℕ → U → U → Prop) (Y : N → U)
include A

theorem eq_bit : Same R (diagram C R V Y) x y ↔ Y x=Y y := by
  constructor
  · rintro (⟨i,j,f,h⟩|⟨_,_,_,_,f,_⟩|⟨_,_,_,f,_⟩)
    · obtain ⟨rfl,rfl⟩ := pair_inj (pair_inj f).2
      exact h
    · exact (A.nz _ (pair_inj f).1).elim
    exact (A.nz _ (pair_inj f).1).elim
  exact fun h => .inl ⟨x,y,rfl,h⟩

theorem atom_bit : Atom R (diagram C R V Y) a x y ↔
    ∃ p∈C.nodes, Numeric.num R (sym p)=a ∧ V (sym p) (Y x) (Y y) := by
  constructor
  · rintro (⟨_,_,f,_⟩|⟨p,w,i,j,f,h⟩|⟨_,_,_,f,_⟩)
    · exact (A.nz _ (pair_inj f).1.symm).elim
    · obtain ⟨m,q⟩ := pair_inj (pair_inj f).2
      obtain ⟨rfl,rfl⟩ := pair_inj q
      exact ⟨p,w,m,h⟩
    exact (A.nz _ (A.inj (pair_inj f).1)).elim
  rintro ⟨p,w,rfl,h⟩
  exact .inr (.inl ⟨p,w,x,y,rfl,h⟩)

theorem rel_bit (h : Formula.rel i j k ∈ C.nodes) :
    Atom R (diagram C R V Y) (Numeric.num R i) x y ↔ V i (Y x) (Y y) := by
  rw [A.atom_bit]
  constructor
  · rintro ⟨p,_,g,f⟩
    rwa [A.numeral_inj g] at f
  exact fun f => ⟨_,h,rfl,f⟩

theorem truth_bit (h : p∈C.nodes) (σ : ℕ → N) :
    C.Holds R (diagram C R V Y) p σ ↔ Test.At V p (Y ∘ σ) := by
  constructor
  · rintro (⟨_,_,f,_⟩|⟨_,_,_,_,f,_⟩|⟨q,w,i,f,t⟩)
    · exact (A.nz _ (pair_inj f).1.symm).elim
    · exact (A.nz _ (A.inj (pair_inj f).1.symm)).elim
    obtain ⟨g,u⟩ := pair_inj (pair_inj f).2
    obtain rfl := C.inject w h (A.numeral_inj g)
    exact (use_slots V h fun _ b => congrArg Y (tuple_same u b)).mp t
  intro t
  have k : ∀ i<C.arity, coord R (tuple R C.arity σ) i=σ i := fun _ l => coord_tuple R σ l
  exact .inr (.inr ⟨p,h,tuple R C.arity σ,by
    rw [Schema.loc,Schema.loc,Schema.input,Schema.input,tuple_eq R k],
    (use_slots V h (fun _ l => congrArg Y (k _ l))).mpr t⟩)

theorem coherent_diagram (r : N) : Coherent R (diagram C R V Y) r := by
  simp only [Coherent,A.eq_bit,A.atom_bit]
  refine ⟨trivial,Eq.symm,fun h e => h.trans e,?_⟩
  intro a b
  rw [a,b]

#print axioms truth_bit
end Arithmetic
end GapStudy.GapNext.Ceiling.Checker
