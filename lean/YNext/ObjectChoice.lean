import YNext.Closed

/-! Arbitrary old witnesses are named by old ordinals in the
constructible head. To make the chosen answer unique, choose its
least *description*, not a presumed external well order of the
ambient model. -/
namespace YNext.Inside.Hull
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HullClosure (Cut label Resources)
open Clock (Stage mark Ord brim)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}

open HullCatalog (Value value_def all_covered value_unique)
open HullTriangle (exOld allOld exOrd allOrd)
open HeadClock (obj)
open Clock (slot)
variable {δ : Gate B} {u v w : B.O}


def Low (δ : Gate B) (x : B.O) := ∃ i, i<asStage δ ∧ Value B.H i x

structure Query (B : Case n) where
  holds : B.O→B.O→B.O→Prop
  defined : ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (x y z : Y→B.O), Term Γ (slot B ∘ x) →
    Term Γ (slot B ∘ y) → Term Γ (slot B ∘ z) →
      Def B.V Γ (fun a => holds (x a) (y a) (z a))

theorem low_def {x : Y→B.O} (h : Term Γ (slot B ∘ x)) (δ : Gate B) :
    Def B.V Γ (fun y => Low δ (x y)) := by
  refine exOrd ?_
  intro Z Δ π m z t
  exact (Def.mem t (.const (code B δ))).and (value_def (z:=x ∘ π) t (m.term h))

theorem cover (x : B.O) : ∃ i, Value B.H i x := all_covered _ B.M.vl _

namespace Query
variable (Q : Query B)

def names : Request B where
  holds i j k := ∃ x y z, Value B.H i x ∧ Value B.H j y ∧ Value B.H k z ∧ Q.holds x y z
  defined := by
    intro Y Γ i j k a b c
    refine exOld B.H ?_
    intro Z Δ π m x l
    refine exOld B.H ?_
    intro W Θ ρ p y h
    refine exOld B.H ?_
    intro R Λ τ s z t
    let e := p.trans s
    let f := m.trans e
    exact (value_def (i:=i ∘ π ∘ ρ ∘ τ) (z:=x ∘ ρ ∘ τ) (f.term a) (e.term l)).and
      ((value_def (i:=j ∘ π ∘ ρ ∘ τ) (z:=y ∘ τ) (f.term b) (s.term h)).and
      ((value_def (i:=k ∘ π ∘ ρ ∘ τ) (z:=z) (f.term c) t).and
      (Q.defined _ _ _ (e.term l) (s.term h) t)))

def Admits (δ : Gate B) :=
  ∀ x y, Low δ x → Low δ y → (∃ z, Q.holds x y z) → ∃ z, Low δ z ∧ Q.holds x y z

theorem accepts (h : Closed Q.names δ) : Q.Admits δ := by
  rintro x y ⟨i,a,v⟩ ⟨j,b,w⟩ ⟨z,t⟩
  obtain ⟨k,s⟩ := cover z
  obtain ⟨u,l,X,Y,Z,p,q,r,d⟩ := h i a j b ⟨k,x,y,z,v,w,s,t⟩
  obtain rfl := value_unique v p
  obtain rfl := value_unique w q
  exact ⟨_,⟨_,l,r⟩,d⟩

def First (x y z : B.O) :=
  Q.holds x y z ∧ ∃ i, Value B.H i z ∧
    ∀ j, j< i → ∀ t, Value B.H j t → ¬Q.holds x y t

theorem select (q : ∃ z, Q.holds u v z) : ∃ z, Q.First u v z := by
  let P := fun i : Stage B => ∃ z, Value B.H i z ∧ Q.holds u v z
  have d : Def B.V {mark B} P := by
    refine exOld B.H ?_
    intro Y Δ π m z a
    exact (value_def (i:=π) (m.term (show Term {mark B} (mark B) from .inl rfl)) a).and
      (Q.defined (fun _=>u) (fun _=>v) z (.const _) (.const _) a)
  obtain ⟨x,e⟩ := q
  obtain ⟨k,t⟩ := cover x
  obtain ⟨i,⟨z,l,b⟩,p⟩ := HullTriangle.least_ord d ⟨k,x,t,e⟩
  exact ⟨_,b,i,l,fun _ f _ a w => p _ f ⟨_,a,w⟩⟩

theorem first_unique {t : B.O} (a : Q.First u v w) (b : Q.First u v t) : w=t := by
  obtain ⟨g,i,e,p⟩ := a
  obtain ⟨h,j,l,q⟩ := b
  rcases lt_trichotomy i j with r|r|r
  · exact (q _ r _ e g).elim
  · subst i;exact value_unique e l
  exact (p _ r _ l h).elim

theorem first_low (h : Q.Admits δ) (a : Low δ u) (b : Low δ v)
    (q : Q.First u v w) : Low δ w := by
  obtain ⟨z,⟨j,l,p⟩,t⟩ := h _ _ a b ⟨_,q.1⟩
  obtain ⟨_,i,r,f⟩ := q
  exact ⟨i,(le_of_not_gt (fun g => f _ g _ p t)).trans_lt l,r⟩

end Query
#print axioms Query.accepts
#print axioms Query.first_low
end
end YNext.Inside.Hull
