import YNext.Collect

/-! A coded internally finite function is low exactly when each
of its values is low. This is the condition needed for the numbered
positions of an arbitrary marked route. -/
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

open scoped YNext.Inside.Case
open GapStudy.ThreeSort.Local.Arith.Moves (lt_next zero_bound)


def row (B : Case n) (g : B.O) (i : B.N) (z : B.O) :=
  Mem B.rel z g ∧ ∃ y, Graph.Pair B.rel z (B.number i) y

theorem row_trace (g : B.O) : Trace B (row B g) := by
  intro Y Γ i x h t
  refine (Def.mem t (.const g.val)).and (exOld B.H ?_)
  intro Z Δ π p y e
  exact HullTriangle.pair_old_def (H:=B.H) (x:=B.number ∘ i ∘ π) (y:=y) (z:=x ∘ π)
    (p.term t) (p.term h) e

theorem row_inj {a b : B.O} (p : Graph.OnDomain B.rel u v) {i : B.N} (x : row B u i a)
    (y : row B u i b) : a=b := by
  obtain ⟨m,z,w⟩ := x
  obtain ⟨n,t,g⟩ := y
  have e : Graph.Entry B.rel u (B.number i) z := ⟨a,m,w⟩
  obtain ⟨j,_,l⟩ := p.2 _ (p.domain e)
  have r : z=t := (l _ e).trans (l _ ⟨b,n,g⟩).symm
  subst t
  exact Image.pair_unique B.H.model w g

theorem rows {k : B.N} (p : Graph.OnDomain B.rel u (B.number k)) :
    ImageAt (row B u) k u := by
  intro z
  constructor
  · intro t
    obtain ⟨i,y,l,q⟩ := p.1 _ t
    obtain ⟨j,a,rfl⟩ := older_number k _ l
    exact ⟨_,a,t,_,q⟩
  exact fun ⟨_,_,t,_⟩ => t

theorem Rich.function (a : Rich δ) {i : B.N} (p : Graph.OnDomain B.rel u (B.number i)) :
    Low δ u ↔ ∀ j z, Graph.Entry B.rel u (B.number j) z → Low δ z := by
  constructor
  · exact fun l _ _ q => (a.lowers l q).2
  intro h
  have g (j : B.N) (z : B.O) (e : row B u j z) : Low δ z := by
    obtain ⟨m,y,q⟩ := e
    exact a.join (a.num j) (h j _ ⟨z,m,q⟩) q
  obtain ⟨t,l,b⟩ := a.collect (row_trace u) g (fun _ _ _ => row_inj p) i
  have e : t=u := Image.ext B.H.model fun z => (b z).trans ((rows p) z).symm
  exact e ▸ l

theorem rich_above {I : Type} [Fintype I] (Q : I→Query B) (u : B.O) :
    ∃ δ : Gate B, Low δ u ∧ Rich δ ∧ ∀ i, (Q i).Admits δ := by
  obtain ⟨i,e⟩ := cover u
  obtain ⟨δ,l,t,b⟩ := rich Q i
  exact ⟨δ,⟨_,l,e⟩,t,b⟩

#print axioms Rich.function
#print axioms rich_above
end
end YNext.Inside.Hull
