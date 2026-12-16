/- Adapted from the shared YNext/ClockKey.lean. This version takes a
common bare head with all positive cuts, without arithmetic truth. -/
import StrongUpper.Scene

/-! A finite sequence of complete old-ordinal recursions. No
external well-foundedness is assumed of a head or its number sort. -/
namespace GapStudy.GapNext.StrongUpper.Clock
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical (Axis)
open scoped Classical
noncomputable section
variable {m : ℕ} {B : Scene}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


abbrev Stage (B : Scene) := ↥(HeadClock.O B.H)
abbrev mark (B : Scene) (q : Stage B) : B.U := q.val.val
abbrev slot (B : Scene) (p : B.O) : B.U := p.val
abbrev Tick (B : Scene) (m : ℕ) := Fin m × Stage B

def Before (u v : Tick B m) := u.1<v.1 ∨ u.1=v.1 ∧ u.2<v.2
def Within (u v : Tick B m) := u.1<v.1 ∨ u.1=v.1 ∧ u.2≤v.2
variable {a b t : Tick B m}

theorem Before.irrefl (a : Tick B m) : ¬Before a a := by
  rintro (l|⟨_,l⟩) <;> exact lt_irrefl _ l

theorem Within.refl (a : Tick B m) : Within a a := .inr ⟨rfl,le_rfl⟩

theorem Before.sub (l : Before a b) : Within a b := l.imp_right (fun v => ⟨v.1,v.2.le⟩)

theorem Before.trans (l : Before a b) (u : Before b t) : Before a t := by
  rcases l with l|⟨l,x⟩ <;> rcases u with u|⟨u,y⟩
  · exact .inl (l.trans u)
  · exact .inl (l.trans_eq u)
  · exact .inl (l.trans_lt u)
  exact .inr ⟨l.trans u,x.trans y⟩

theorem Before.combine (l : Before a b) (u : Within b t) : Before a t := by
  rcases l with l|⟨l,x⟩ <;> rcases u with u|⟨u,y⟩
  · exact .inl (l.trans u)
  · exact .inl (l.trans_eq u)
  · exact .inl (l.trans_lt u)
  exact .inr ⟨l.trans u,x.trans_le y⟩

theorem Within.trans (l : Within a b) (u : Within b t) : Within a t := by
  rcases l with l|⟨l,x⟩ <;> rcases u with u|⟨u,y⟩
  · exact .inl (l.trans u)
  · exact .inl (l.trans_eq u)
  · exact .inl (l.trans_lt u)
  exact .inr ⟨l.trans u,x.trans y⟩

theorem decomp (l : Within a b) : Before a b ∨ a=b := by
  rcases l with l|⟨l,h⟩
  · exact .inl (.inl l)
  exact h.lt_or_eq.imp (fun p => .inr ⟨l,p⟩) (Prod.ext l)

theorem cover (B : Scene) : Local.Bound B.H B.H.height (mark B) :=
  ⟨.height,HullTriangle.bounded B.H⟩

theorem prior {x y : Y→Stage B} (i j : Fin m) (g : Term B.H Γ (mark B ∘ x))
    (v : Term B.H Γ (mark B ∘ y)) :
    Def B.H Γ (fun w => Before (i,x w) (j,y w)) :=
  (Def.constProp B.H (i<j)).or ((Def.constProp B.H (i=j)).and (Def.mem g v))

theorem inside {x y : Y→Stage B} (i j : Fin m) (g : Term B.H Γ (mark B ∘ x))
    (v : Term B.H Γ (mark B ∘ y)) :
    Def B.H Γ (fun w => Within (i,x w) (j,y w)) :=
  (Def.constProp B.H (i<j)).or ((Def.constProp B.H (i=j)).and
    ((Def.mem v g).neg.congr fun w => not_lt (a:=y w) (b:=x w)))

theorem induct (P : Tick B m→Prop)
    (small : ∀ i : Fin m, BoundedDef.Def B.V {mark B} (fun y => P (i,y)))
    (step : ∀ t, (∀ j, Before j t → P j) → P t) : ∀ t, P t := by
  suffices g : ∀ i : Fin m, ∀ y : Stage B, P (i,y) from fun t => g t.1 t.2
  intro i
  induction i using (wellFounded_lt (α:=Fin m)).induction with
  | h i h =>
    intro y
    by_contra q
    obtain ⟨x,z,b⟩ := HullTriangle.least_ord (small i).neg ⟨y,q⟩
    apply z
    apply step
    rintro ⟨k,p⟩ (u|⟨u,v⟩)
    · exact h _ u _
    change k=i at u;subst k
    exact of_not_not (b _ v)

#print axioms induct
end
end GapStudy.GapNext.StrongUpper.Clock
