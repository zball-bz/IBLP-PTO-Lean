import KPLevels.PartTests

/-! Obtain a partial table for each well-formed formula by
induction down the parser. The witnesses to be collected include
a domain over which the table itself can be checked. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse Truth

def Prospect (V : Relation U) (w a d f c : U) :=
  SafeHull V c ∧ Mem V w c ∧ Mem V a c ∧ Mem V d c ∧
  ∃b, Mem V b c ∧ ∃t, Mem V t c ∧ Mem V f b ∧ PartHere V c a d b t

theorem check_Prospect [Nonempty U] (u : Term Γ f0) (v : Term Γ f1)
    (w : Term Γ f2) (t : Term Γ f3) (s : Term Γ f4) :
    Def V Γ (fun z => Prospect V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z)) := by
  unfold Prospect;kp_form

def HasPart (V : Relation U) (a d f : U) := ∃b t, Mem V f b ∧ Part V a d b t

namespace Core
variable (H : Core V) [Nonempty U]
include H

theorem prospect (a d f : U) : HasPart V a d f ↔ ∃c, Prospect V H.omega a d f c := by
  constructor
  · rintro ⟨b,t,m,p⟩
    obtain ⟨c,s,w,h,k,n,l⟩ := H.room4 a d b t
    exact ⟨c,s,w,h,k,b,n,t,l,m,(H.part_here s.1 w h k n l).mpr p⟩
  rintro ⟨c,s,w,h,k,b,n,t,l,m,p⟩
  exact ⟨b,t,m,(H.part_here s.1 w h k n l).mp p⟩

theorem extend_part (p : Part V a d b t) (k : Good V b f) : HasPart V a d f := by
  by_cases m : Mem V f b
  · exact ⟨b,t,m,p⟩
  obtain ⟨u,e⟩ := H.kp.adjoin b f
  obtain ⟨s,g⟩ := H.growth a d f t
  exact ⟨u,s,(e _).mpr (.inr rfl),p.kp_grow H m k e g⟩

theorem build_part (h : Well V f n) (a d : U) : HasPart V a d f := by
  obtain ⟨_,s,m,tree⟩ := h
  have p : E1 V {id} (HasPart V a d) :=
    (E1.some (P:=fun f c => Prospect V H.omega a d f c) (by kp_form)).congr
      fun x => (H.prospect _ _ x).symm
  have r : FO V {id} (fun x => Mem V x s → HasPart V a d x) :=
    (FO.small (Def.mem ident (.const s))).imp p.first
  refine H.deep r ?_ f m
  intro x four six q
  obtain ⟨n,p,l,k⟩ := tree _ q
  rcases k with ⟨k,h⟩|⟨k,y,u⟩|⟨k,i,j,t,⟨mi,ai⟩,mj,aj⟩|⟨k,y,t,m',l'⟩
  · obtain ⟨z,e⟩ := H.kp.empty
    have ok : Part V a d z z := ⟨fun _ t => (e _ t).elim,
      fun _ t => (e _ t).elim,fun _ _ _ t => (e _ t).elim⟩
    exact H.extend_part ok ⟨n,p,l,.inl ⟨k,h⟩⟩
  · obtain ⟨b,t,h,g⟩ := four _ (k.down (i:=0) rfl) y
    exact H.extend_part g ⟨n,p,l,.inr (.inl ⟨k,h,u⟩)⟩
  · obtain ⟨b,t₁,h,g⟩ := six _ (k.down (i:=2) (Parse.Descent.below (k:=0) t (.inl rfl) rfl)) mi
    obtain ⟨c,t₂,v,w⟩ := six _ (k.down (i:=2) (Parse.Descent.below (k:=0) t (.inr rfl) rfl)) mj
    obtain ⟨x,r⟩ := H.kp.merge b c
    obtain ⟨z,y⟩ := H.kp.merge t₁ t₂
    exact H.extend_part (g.kp_merge H w r y) ⟨n,p,l,.inr (.inr (.inl
      ⟨k,i,j,t,⟨(r _).mpr (.inl h),ai⟩,(r _).mpr (.inr v),aj⟩))⟩
  obtain ⟨b,t₁,h,g⟩ := four _ (k.down (i:=0) rfl) m'
  exact H.extend_part g ⟨n,p,l,.inr (.inr (.inr ⟨k,y,t,h,l'⟩))⟩

#print axioms build_part
end Core
end
end GapStudy.Separation
