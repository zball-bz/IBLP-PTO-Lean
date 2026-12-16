/-
Adapted from OneYTruth/Gap/AuxClassOmega.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here ground predicates use
the low language of a three-sorted model with arbitrary family parameters.
-/
import GapNext.RichBasic
/-! The expanded language may define a new inductive class.
Its trace on the original numbers is still an admitted real. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
    {A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)} {P Q : X → Prop}

namespace Tower
open SetTree (Obj Expr)

open scoped Classical
noncomputable section
open Thin Reduct Second.Formula

variable (a o : U B A)
abbrev nat (B : ThreeSort.Model) (A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)) (i : B.N) :
    U B A := .inl (SetTree.num A i)

theorem zero (z : U B A) : ¬mem z (nat B A A.raw.zero) := by
  cases z with
  | inl z => exact SetTree.zero A z
  | inr t => exact id

theorem successor (i : B.N) (z : U B A) :
    mem z (nat B A (A.raw.S i)) ↔ mem z (nat B A i) ∨ z = nat B A i := by
  cases z with
  | inl z => simpa [mem,base,nat] using SetTree.successor A i z
  | inr t => simp [nat,mem,kids]

theorem numbers (z : U B A) : mem z (.inl (SetTree.omega A)) ↔ ∃ i, z = nat B A i := by
  cases z with
  | inl z => simpa [nat,mem,base,eq_comm] using SetTree.numbers A z
  | inr t => simp [nat,mem,kids]

variable (h : LowCA B)
include h
theorem least : Head.Omega (V a o) (.inl (SetTree.omega A)) := by
  constructor
  · refine ⟨⟨_, (numbers _).mpr ⟨_,rfl⟩,zero⟩,?_⟩
    intro x l
    obtain ⟨i,rfl⟩ := (numbers _).mp l
    exact ⟨_,(numbers _).mpr ⟨_,rfl⟩,successor i⟩
  intro x g z l
  obtain ⟨i,rfl⟩ := (numbers _).mp l
  have d : (Arithmetic.Reals B) (fun i => mem (nat B A i) x) := by
    refine close h ?_
    intro X Γ f t
    exact members x (SetTree.node_def (Γ.old) (SetTree.natGraph A) _ t).expr
  refine A.nat_induct _ d ?_ i
  intro j t
  rcases A.pred j with rfl|⟨k,rfl⟩
  · obtain ⟨u,m,e⟩ := g.1
    have q : nat B A A.raw.zero = u := ext fun _ => iff_of_false (zero _) (e _)
    exact q.symm ▸ m
  obtain ⟨u,m,e⟩ := g.2 (nat B A k) (t k (A.lt_succ k))
  have q : nat B A (A.raw.S k) = u := ext fun _ => (successor k _).trans (e _).symm
  exact q.symm ▸ m

theorem basic (p : Formula) (m : Basic true p) :
    Valid (V a o) (fun _ => True) p := by
  intro σ ζ _
  cases m with
  | ext =>
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Formula.Real,bel,
      update_self,update_of_ne]
    exact ext
  | empty =>
    simp (disch := decide) only [emptyAx,Formula.Real,real_all,update_self,update_of_ne]
    exact ⟨_,zero⟩
  | pair =>
    simp (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Formula.Real,bel,
      update_self,update_of_ne]
    exact pair _ _
  | union =>
    simp (disch := decide) only [unionAx,bounded,real_all,real_iffF,Formula.Real,bel,
      update_self,update_of_ne]
    exact union _
  | infinity =>
    exact ⟨.inl (SetTree.omega A),(Head.inductive_real 0 (by decide) (by decide)).mpr
      (by rw [update_self]; exact (least a o h).1)⟩
  | reg =>
    simp (disch := decide) only [regAx,Formula.Real,real_imp,real_all,update_self,update_of_ne]
    exact regular h _
  | sep m f => exact (real_select f).mpr (separate a o m σ ζ)

#print axioms basic
end
end Tower
end GapStudy.GapNext.Rich

