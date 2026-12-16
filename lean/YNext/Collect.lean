import YNext.TransitiveCut

/-! Closure under internally finite sets of low objects. The domain
may be a nonstandard initial segment, so an external finite union
argument would not suffice. -/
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


def add (B : Case n) : Query B where
  holds x y z := ∀ p, Mem B.rel p z ↔ Mem B.rel p x ∨ p=y
  defined := by
    intro Y Γ x y z h k p
    refine allOld B.H ?_
    intro Z Δ π q t l
    exact (Def.mem l (q.term p)).iff ((Def.mem l (q.term h)).or
      (HullTriangle.eq_old_def (x:=t) (y:=y ∘ π) l (q.term k)))

structure Rich (δ : Gate B) : Prop extends Core δ where
  extend : (add B).Admits δ

theorem rich {I : Type} [Fintype I] (Q : I→Query B) (x : Stage B) :
    ∃ δ : Gate B, x<asStage δ ∧ Rich δ ∧ ∀ i, (Q i).Admits δ := by
  let R : Option I→Query B := fun i => Option.elim i (add B) Q
  obtain ⟨δ,t,a,g⟩ := sealed R x
  exact ⟨δ,t,⟨a,g none⟩,fun i => g (some i)⟩

def Trace (B : Case n) (R : B.N→B.O→Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (i : Y→B.N) (x : Y→B.O),
    Term Γ (Case.Val B ∘ i) → Term Γ (slot B ∘ x) → Def B.V Γ (fun y => R (i y) (x y))

def ImageAt (R : B.N→B.O→Prop) (i : B.N) (s : B.O) :=
  ∀ x, Mem B.rel x s ↔ ∃ j, j< i ∧ R j x

theorem number_lt (i j : B.N) : i<j ↔ Mem B.V i.val j.val :=
  B.below_num i j

theorem older_number (i : B.N) (a : B.O) (p : Mem B.rel a (B.number i)) :
    ∃ j : B.N, j< i ∧ B.number j=a := by
  have k : Mem B.rel a B.ω := omega_sub B.H _ ((B.H.numbers _).mp i.property) _ p
  obtain ⟨j,rfl⟩ := NatPlus.numbers B.H _ k
  exact ⟨j,(number_lt j i).mpr p,rfl⟩

theorem trace_def {R : B.N→B.O→Prop} (h : Trace B R) (δ : Gate B) :
    Def B.V {Case.Val B} (fun i => ∃ t, Low δ t ∧ ImageAt R i t) := by
  have u : Term {Case.Val B} (Case.Val B) := .inl rfl
  refine exOld B.H ?_
  intro Y Γ π a t b
  refine (low_def (x:=t) b δ).and (allOld B.H ?_)
  intro Z Δ ρ k x v
  refine (Def.mem v (k.term b)).iff ?_
  have f := k.term (a.term u)
  refine Def.ex (S:=fun z : Z×B.N => z.2<π (ρ z.1) ∧ R z.2 (x z.1)) ?_ (numbers B.H)
  have z := Term.snd Δ (nat (V:=B.V))
  exact ((Def.mem z (f.fst _)).congr (fun w => (number_lt _ _).symm)).and
    (h Prod.snd (x ∘ Prod.fst) z (v.fst _))

namespace Rich
variable (a : Rich δ)
include a

theorem collect {R : B.N→B.O→Prop} (h : Trace B R)
    (l : ∀ i z, R i z → Low δ z) (f : ∀ i x y, R i x → R i y → x=y) (i : B.N) :
    ∃ t, Low δ t ∧ ImageAt R i t := by
  apply Case.walk _ (trace_def h δ)
  · refine ⟨_,a.num 0,fun t => iff_of_false ?_ ?_⟩
    · intro e
      obtain ⟨j,g,_⟩ := older_number _ t e
      exact g.not_ge (zero_bound B.A j)
    rintro ⟨j,g,_⟩
    exact g.not_ge (zero_bound B.A j)
  rintro j ⟨u,m,p⟩
  by_cases q : ∃ z, R j z
  · obtain ⟨z,t⟩ := q
    obtain ⟨s,w,b⟩ := a.extend u z m (l _ _ t) (HeadClock.NameCode.adjoin B.H _ _)
    refine ⟨s,w,fun x => (b x).trans ?_⟩
    rw [p]
    constructor
    · rintro (⟨k,l,e⟩|rfl)
      · exact ⟨_,(lt_next B.A _ _).mpr l.le,e⟩
      exact ⟨_,(lt_next B.A _ _).mpr le_rfl,t⟩
    rintro ⟨i,l,e⟩
    rcases ((lt_next B.A _ _).mp l).lt_or_eq with g|rfl
    · exact .inl ⟨_,g,e⟩
    exact .inr (f _ _ _ e t)
  refine ⟨u,m,fun x => (p x).trans ?_⟩
  constructor
  · rintro ⟨k,l,e⟩
    exact ⟨_,(lt_next B.A _ _).mpr l.le,e⟩
  rintro ⟨k,l,e⟩
  rcases ((lt_next B.A _ _).mp l).lt_or_eq with g|rfl
  · exact ⟨_,g,e⟩
  exact (q ⟨_,e⟩).elim

end Rich
#print axioms rich
#print axioms Rich.collect
end
end YNext.Inside.Hull
