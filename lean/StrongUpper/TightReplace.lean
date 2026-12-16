/- Adapted from the shared YNext/TightReplace.lean. This version takes a
common bare head with all positive cuts, without arithmetic truth. -/
import StrongUpper.TightTranslate
import StrongUpper.Pick

/-! Separation and replacement in the old head itself. The input
tests can use all the bounded local-language combinators, with no
extra class parameters. -/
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

open Language (Object object)

def Unary (B : Scene) (P : B.O→Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (x : Y→B.O), Object B Γ x →
    Local.Def B.H Γ (fun z => P (x z))

def Relation (B : Scene) (P : B.O→B.O→Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (x y : Y→B.O), Object B Γ x → Object B Γ y →
    Local.Def B.H Γ (fun z => P (x z) (y z))

theorem Unary.old {P : B.O→Prop} (w : Unary B P) : Test B {id} P :=
  inside (w id (object (.inl ⟨_,rfl,rfl⟩)))

theorem Relation.old {P : B.O→B.O→Prop} (w : Relation B P) :
    Test B {Prod.fst,Prod.snd} (fun z : B.O×B.O => P z.1 z.2) :=
  inside (w Prod.fst Prod.snd (object (.inl ⟨_,.inl rfl,rfl⟩))
    (object (.inl ⟨_,.inr rfl,rfl⟩)))

theorem Unary.separate {P : B.O→Prop} (w : Unary B P) (t : B.O) :
    ∃ b, ∀ x, Mem B.rel x b ↔ Mem B.rel x t ∧ P x := by
  obtain ⟨φ,m,σ,u,e⟩ := w.old
  let d := fun i => if σ i=id then 0 else i+3
  let env := fun i => if i=1 then t else σ (i-3) t
  obtain ⟨q,h,p,v⟩ := renameOld m d (Reduct.width φ+4) (by
    intro i b;have := BoundedDef.free_lt b;unfold d;split <;> omega)
  have f : ¬q.free false 2 := by
    intro b;obtain ⟨i,_,l⟩ := p _ b;unfold d at l;split at l <;> omega
  obtain ⟨b,l⟩ := B.H.model.separate _ h f env (fun _ _=>False)
  refine ⟨b,fun x => (l x).trans ?_⟩
  rw [show env 1=t by simp [env]]
  refine and_congr Iff.rfl ((v _).trans (Iff.trans ?_ (e x)))
  apply Iff.of_eq
  apply congrArg (Sat B.rel φ)
  funext i
  simp only [comp_apply,d]
  split
  · next k => rw [update_self,k];rfl
  next k =>
    rw [update_of_ne (by omega)]
    obtain ⟨y,z⟩ := (u i).resolve_left k
    simp only [env,if_neg (show i+3≠1 by omega),Nat.add_sub_cancel,z]

theorem Relation.replace {P : B.O→B.O→Prop} (w : Relation B P) (t : B.O)
    (single : ∀ x, Mem B.rel x t → ∃ y, ∀ z, P x z ↔ z=y) :
    ∃ b, ∀ y, Mem B.rel y b ↔ ∃ x, Mem B.rel x t ∧ P x y := by
  obtain ⟨φ,m,σ,u,e⟩ := w.old
  let d := fun i => if σ i=Prod.fst then 0 else if σ i=Prod.snd then 1 else i+5
  let env := fun i => if i=2 then t else σ (i-5) (t,t)
  obtain ⟨q,h,p,v⟩ := renameOld m d (Reduct.width φ+6) (by
    intro i b;have := BoundedDef.free_lt b;unfold d;split_ifs <;> omega)
  have f : ∀ j, 3≤j → j≤4 → ¬q.free false j := by
    intro j a b z;obtain ⟨i,_,l⟩ := p _ z;unfold d at l;split_ifs at l <;> omega
  have b (x y : B.O) :
      Sat B.rel q (Function.update (Function.update env 0 x) 1 y) ↔ P x y := by
    refine (v _).trans (Iff.trans ?_ (e (x,y)))
    apply Iff.of_eq
    apply congrArg (Sat B.rel φ)
    funext i
    simp only [comp_apply,d]
    split
    · next k => rw [update_of_ne (by decide : (0:ℕ)≠1),update_self,k]
    split
    · next k => rw [update_self,k]
    next l =>
      rename_i k
      rw [update_of_ne (by omega),update_of_ne (by omega)]
      obtain ⟨y₀,z⟩ := (u i).resolve_left (fun a => a.elim k l)
      simp only [env,if_neg (show i+5≠2 by omega),Nat.add_sub_cancel,z]
  have eq : env 2=t := if_pos rfl
  obtain ⟨r,c⟩ := B.H.model.replace _ h (f 3 le_rfl (by decide)) (f 4 (by decide) le_rfl)
    env (fun _ _=>False) (fun x a => by
      rw [eq] at a
      obtain ⟨y,l⟩ := single x a
      exact ⟨y,fun z => (b x z).trans (l z)⟩)
  exact ⟨r,fun y => (c y).trans (exists_congr (fun x => and_congr (by rw [eq]) (b x y)))⟩

#print axioms Unary.separate
#print axioms Relation.replace
end
end GapStudy.GapNext.StrongUpper.Inner
