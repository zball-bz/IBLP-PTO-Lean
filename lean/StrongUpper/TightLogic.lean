/- Adapted from the shared YNext/TightLogic.lean. This version takes a
common bare head with all positive cuts, without arithmetic truth. -/
import StrongUpper.ClockSolve

/-! Internalization of the bounded game language. We specialize
the variable-renaming argument of OneYTruth/Gap/OldLogic.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be
(Apache-2.0, see ../LICENSE-WO-PTO-Lean), allowing arbitrary fixed
old parameters in the given input model. -/
namespace GapStudy.GapNext.StrongUpper.Inner
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Formula Function Bare Bare.Endpoint EdgeCode
open BoundedDef (up)
open HeadClock.OldDef (renameOld)
open scoped Classical
noncomputable section
variable {B : Scene} {Y Z : Type}
variable {Γ : Set (Y→B.O)} {Δ : Set (Z→B.O)}
variable {P Q : Y→Prop} {f g : Y→B.O} {x y : Y→B.U} {u v w : B.O}


def Test (B : Scene) (Γ : Set (Y→B.O)) (P : Y→Prop) :=
  ∃ p : Formula, Matrix false p ∧ ∃ σ : ℕ→Y→B.O, (∀ i, BoundedDef.Term Γ (σ i)) ∧
    ∀ y, Sat B.rel p (fun i => σ i y) ↔ P y

namespace Test

theorem congr (p : Test B Γ P) (e : ∀ y, P y ↔ Q y) : Test B Γ Q :=
  (show P=Q from funext fun y => propext (e y)) ▸ p

theorem neg (p : Test B Γ P) : Test B Γ (fun y => ¬P y) := by
  obtain ⟨φ,m,σ,t,w⟩ := p
  exact ⟨φ.neg,.neg m,σ,t,fun y => not_congr (w y)⟩

theorem and (p : Test B Γ P) (q : Test B Γ Q) : Test B Γ (fun y => P y ∧ Q y) := by
  obtain ⟨φ,m,σ,t,v⟩ := p
  obtain ⟨ψ,l,τ,e,w⟩ := q
  obtain ⟨a,c,_,s⟩ := renameOld m (fun i => 2*i) (2*Reduct.width φ+1)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  obtain ⟨b,d,_,r⟩ := renameOld l (fun i => 2*i+1) (2*Reduct.width ψ+2)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  let f := fun i => if i%2=0 then σ (i/2) else τ (i/2)
  have h (i) : f (2*i)=σ i := by simp [f]
  have k (i) : f (2*i+1)=τ i := by
    simp (disch:=omega) only [f,if_neg,show (2*i+1)/2=i by omega]
  refine ⟨a.and b,.both c d,f,?_,fun y => and_congr ((s _).trans ?_) ((r _).trans ?_)⟩
  · intro i;unfold f;split
    · exact t _
    exact e _
  · simpa only [comp_def,h] using v y
  simpa only [comp_def,k] using w y

theorem or (p : Test B Γ P) (q : Test B Γ Q) : Test B Γ (fun y => P y ∨ Q y) :=
  (p.neg.and q.neg).neg.congr (fun _ => by tauto)

theorem eq (l : BoundedDef.Term Γ f) (r : BoundedDef.Term Γ g) :
    Test B Γ (fun y => f y=g y) := by
  refine ⟨.eq 0 1,.eq _ _,fun i => if i=0 then f else g,?_,fun y => ?_⟩
  · intro i;dsimp only;split <;> assumption
  simp [Sat,Real]

theorem mem (l : BoundedDef.Term Γ f) (r : BoundedDef.Term Γ g) :
    Test B Γ (fun y => Mem B.rel (f y) (g y)) := by
  refine ⟨bel 0 1,.mem _ _,fun i => if i=0 then f else g,?_,fun y => ?_⟩
  · intro i;dsimp only;split <;> assumption
  simp [Sat,Real,bel,Mem]

theorem fixed (B : Scene) {Γ : Set (Y→B.O)} (p : Prop) : Test B Γ (fun _ => p) := by
  have t : Test B Γ (fun _ => B.ω=B.ω) := eq (.const _) (.const _)
  by_cases h : p
  · exact t.congr fun _ => iff_of_true rfl h
  exact t.neg.congr fun _ => iff_of_false (not_not_intro rfl) h

theorem ord (l : BoundedDef.Term Γ f) : Test B Γ (fun y => Head.Ord B.rel (f y)) := by
  have tr (i : ℕ) : Matrix false (transSet i) :=
    Val.all_matrix _ (Val.imp_matrix (.mem _ _) (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (.mem _ _))))
  exact ⟨ordSet 0,.both (tr _) (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (tr _))),
    fun _ => f,fun _ => l,fun _ => Head.ord_real 0 (by decide) (by decide) (by decide)⟩

theorem existsOld {P : Y→B.O→Prop}
    (p : Test B (up Γ id) (fun z => P z.1 z.2)) :
    Test B Γ (fun y => ∃ w, P y w) := by
  obtain ⟨φ,m,σ,t,v⟩ := p
  choose e h using fun i => (t i).split B.ω
  let slot := fun i => if σ i=Prod.snd then 0 else i+1
  obtain ⟨q,l,_,w⟩ := renameOld m slot (Reduct.width φ+2) (by
    intro i b;have := BoundedDef.free_lt b;unfold slot;split <;> omega)
  refine ⟨.ex 0 q,.exists' _ rfl l,fun i => e (i-1),fun i =>
    (h _).elim And.left And.left,fun y => exists_congr fun z => (w _).trans ?_⟩
  apply Iff.trans _ (v (y,z))
  apply Iff.of_eq
  apply congrArg (Sat B.rel φ)
  funext i
  simp only [comp_apply,slot]
  split
  · next k => rw [update_self,k]
  next k =>
    rw [update_of_ne (by omega),Nat.add_sub_cancel]
    exact (congrFun ((h i).resolve_right (fun p => k p.2)).2 (y,z)).symm

end Test

#print axioms Test.existsOld
end
end GapStudy.GapNext.StrongUpper.Inner
