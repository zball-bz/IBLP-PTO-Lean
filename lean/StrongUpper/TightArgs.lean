/- Adapted from the shared YNext/TightArgs.lean. This version takes a
common bare head with all positive cuts, without arithmetic truth. -/
import StrongUpper.TightLogic

/-! The only non-old point that can occur as a quantified
element of a safe bound is the height itself. -/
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


def Arg (B : Scene) (Γ : Set (Y→B.O)) (x : Y→B.U) :=
  (∃ f, BoundedDef.Term Γ f ∧ x=Clock.slot B ∘ f) ∨
  ∃ z, Local.Safe B.H z ∧ x=fun _ => z

theorem constant_eq {c : B.U} (h : BoundedDef.Term Γ f) :
    Test B Γ (fun y => (f y).val=c) := by
  by_cases l : B.V 9 c c
  · exact (Test.eq h (.const (⟨c,l⟩ : B.O))).congr
      (fun _ => ⟨congrArg Subtype.val,fun t => Subtype.ext t⟩)
  exact (Test.fixed B False).congr fun z =>
    ⟨False.elim,fun e => l (e ▸ (f z).property)⟩

theorem safe_mem {c : B.U} (h : BoundedDef.Term Γ f) (l : Local.Safe B.H c) :
    Test B Γ (fun y => Mem B.V (f y).val c) := by
  cases l with
  | old e => exact Test.mem h (.const ⟨_,e⟩)
  | carrier =>
    exact (Test.fixed B True).congr fun z =>
      iff_of_true trivial ((B.H.old _).mp (f z).property)
  | height => exact (Test.ord h).congr fun _ => (B.H.height_iff _).symm
  | enlarged e =>
    have t := (Test.ord h).congr (Q:=fun y => Mem B.V (f y).val B.H.height)
      fun _ => (B.H.height_iff _).symm
    exact (t.or (constant_eq h)).congr fun _ => (e _).symm

namespace Arg

theorem constant {c : B.U} (v : Local.Safe B.H c) :
    Arg B Γ (fun _=> c) := .inr ⟨_,v,rfl⟩

theorem old (h : BoundedDef.Term Γ f) : Arg B Γ (Clock.slot B ∘ f) :=
  .inl ⟨_,h,rfl⟩

theorem next (h : Arg B Γ x) :
    Arg B (up Γ id) (fun z => x z.1) := by
  rcases h with ⟨f,p,rfl⟩|⟨c,v,rfl⟩
  · exact old (p.fst id)
  exact constant v

theorem here (B : Scene) (Γ : Set (Y→B.O)) :
    Arg B (up Γ id) (fun z => z.2.val) := old (BoundedDef.Term.snd _ id)

theorem eq (h : Arg B Γ x) (k : Arg B Γ y) : Test B Γ (fun z => x z=y z) := by
  rcases h with ⟨f,p,rfl⟩|⟨c,_,rfl⟩ <;> rcases k with ⟨g,q,rfl⟩|⟨d,_,rfl⟩
  · exact (Test.eq p q).congr fun _ => Subtype.val_injective.eq_iff.symm
  · exact constant_eq p
  · exact (constant_eq (c:=c) q).congr fun _ => eq_comm
  exact Test.fixed _ _

theorem mem (h : Arg B Γ x) (k : Arg B Γ y) : Test B Γ (fun z => Mem B.V (x z) (y z)) := by
  rcases h with ⟨f,p,rfl⟩|⟨c,_,rfl⟩ <;> rcases k with ⟨g,q,rfl⟩|⟨d,v,rfl⟩
  · exact Test.mem p q
  · exact safe_mem p v
  · by_cases e : B.V 9 c c
    · exact Test.mem (.const ⟨_,e⟩) q
    exact (Test.fixed B False).congr fun z =>
      ⟨False.elim,fun t => e (B.H.closed (g z).property t)⟩
  exact Test.fixed _ _

theorem range (h : Arg B Γ x) (z : Y) (t : B.U) (p : Mem B.V t (x z)) :
    B.V 9 t t ∨ t=B.H.height := by
  rcases h with ⟨f,_,rfl⟩|⟨c,w,rfl⟩
  · exact .inl (B.H.closed (f z).property p)
  cases w with
  | old e => exact .inl (B.H.closed e p)
  | carrier => exact .inl ((B.H.old _).mpr p)
  | height => exact .inl ((B.H.ordinals _).mp p).1
  | enlarged g => exact ((g _).mp p).imp_left (fun a => ((B.H.ordinals _).mp a).1)

theorem bounded {P : Y→B.U→Prop} (h : Arg B Γ x)
    (p : Test B (up Γ id) (fun t => P t.1 t.2.val))
    (k : Test B Γ (fun t => P t B.H.height)) :
    Test B Γ (fun t => ∃ y, Mem B.V y (x t) ∧ P t y) := by
  have a := Test.existsOld (P:=fun t y => Mem B.V y.val (x t) ∧ P t y.val)
    (((here B Γ).mem h.next).and p)
  have b := ((constant .height).mem h).and k
  refine (a.or b).congr fun y => ⟨?_,?_⟩
  · rintro (⟨u,t,k⟩|k)
    · exact ⟨_,t,k⟩
    exact ⟨_,k⟩
  rintro ⟨u,t,q⟩
  rcases h.range y u t with d|rfl
  · exact .inl ⟨⟨_,d⟩,t,q⟩
  exact .inr ⟨t,q⟩

end Arg
#print axioms Arg.bounded
end
end GapStudy.GapNext.StrongUpper.Inner
