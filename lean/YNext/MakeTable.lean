import YNext.Writes

/-! Finite tabulation with a sparse domain and old-set entries.
No induction on a nonstandard number is assumed externally. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage mark Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}

open scoped YNext.Inside.Case
open GapStudy.ThreeSort.Local.Arith.Moves (lt_next zero_bound)
variable {D : B.N→Prop} {L : B.N→B.O} {g h l r : B.O} {i k : B.N}


def CanWrite (D : B.N→Prop) (L : B.N→B.O) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (x : Y→B.N) (u : Y→B.O), Number B Γ x → Object B Γ u →
    Def B.H Γ (fun y => D (x y) ∧ L (x y)=u y)

theorem selfN (B : Case n) : Number B {Case.Val B} id :=
  Eval.number B.H (.inl rfl)

theorem selfO (B : Case n) : Object B {Clock.slot B} id :=
  object (.inl rfl)

theorem CanWrite.small (p : CanWrite D L) (a : Number B Γ x) (b : Object B Γ u) :
    Def B.H Γ (fun y => Writes (fun i => i<x y ∧ D i) L (u y)) := by
  unfold Writes
  let P (y : Y) (z : B.O) := ∃ i : B.N, i<x y ∧ ∃ t : B.O, 
    (D i ∧ L i=t) ∧ z=box (B.number i) t
  have t : Def B.H Γ (fun y => ∀ z : B.O, Mem B.rel z (u y) ↔ P y z) := by
    unfold P
    apply everyO
    apply Local.Def.iff
    · inside_form
    apply someN
    apply Local.Def.and
    · inside_form
    apply someO
    apply Local.Def.and
    · apply p <;> inside_form
    inside_form
  exact t.congr fun y => forall_congr' fun z => iff_congr Iff.rfl ⟨by
    rintro ⟨i,e,t,⟨d,rfl⟩,m⟩
    exact ⟨_,⟨e,d⟩,m⟩,by
    rintro ⟨i,⟨e,d⟩,m⟩
    exact ⟨_,e,_,⟨d,rfl⟩,m⟩⟩

theorem CanWrite.partialTable (p : CanWrite D L) (k : B.N) :
    ∃ g, Writes (fun i=> i<k ∧ D i) L g := by
  have t : Def B.H {Case.Val B} (fun j => ∃ g, Writes (fun i=> i<j ∧ D i) L g) :=
    exObj fun _ a _ q => p.small ((selfN B).comp _ a) q
  apply Case.walk _ t.forget
  · refine ⟨null B,fun z => iff_of_false ?_ ?_⟩
    · intro e
      obtain ⟨j,l,_⟩ := Hull.older_number _ z e
      exact l.not_ge (zero_bound B.A _)
    rintro ⟨j,⟨l,_⟩,_⟩
    exact l.not_ge (zero_bound B.A _)
  rintro i ⟨g,a⟩
  by_cases h : D i
  · obtain ⟨s,w⟩ := HeadClock.NameCode.adjoin B.H g (box (B.number i) (L i))
    refine ⟨s,fun z => (w z).trans ?_⟩
    rw [a]
    constructor
    · rintro (⟨j,⟨q,m⟩,l⟩|e)
      · exact ⟨j,⟨(lt_next B.A _ _).mpr q.le,m⟩,l⟩
      exact ⟨i,⟨(lt_next B.A _ _).mpr le_rfl,h⟩,e⟩
    rintro ⟨j,⟨l,m⟩,e⟩
    rcases ((lt_next B.A _ _).mp l).lt_or_eq with k|rfl
    · exact .inl ⟨j,⟨k,m⟩,e⟩
    exact .inr e
  refine ⟨g,a.change (fun j => ⟨fun e => ⟨(lt_next B.A _ _).mpr e.1.le,e.2⟩,?_⟩)
      fun _ _ => rfl⟩
  rintro ⟨l,m⟩
  rcases ((lt_next B.A _ _).mp l).lt_or_eq with k|rfl
  · exact ⟨k,m⟩
  exact (h m).elim

theorem CanWrite.table (p : CanWrite D L) (bd : ∀ i,D i→i<k) :
    ∃ g, Writes D L g := by
  obtain ⟨g,w⟩ := p.partialTable k
  exact ⟨g,w.change (fun j => ⟨And.right,fun e => ⟨bd _ e,e⟩⟩) (fun _ _ => rfl)⟩

#print axioms CanWrite.table
end
end YNext.Inside.Language
