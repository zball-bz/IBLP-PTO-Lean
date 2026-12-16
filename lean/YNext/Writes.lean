import YNext.Recognize
import YNext.FiniteMap

/-! Canonical sparse arrays on numbered positions. -/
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


def Writes (D : B.N→Prop) (L : B.N→B.O) (g : B.O) :=
  ∀ z, Mem B.rel z g ↔ ∃ i, D i ∧ z=box (B.number i) (L i)

namespace Writes

theorem value (a : Writes D L g) (b : D i) : Graph.Entry B.rel g (B.number i) (L i) :=
  ⟨_,(a _).mpr ⟨i,b,rfl⟩,box_spec _ _⟩

theorem read (a : Writes D L g) :
    Graph.Entry B.rel g (B.number i) l ↔ D i ∧ L i=l := by
  constructor
  · rintro ⟨z,m,e⟩
    obtain ⟨j,b,rfl⟩ := (a _).mp m
    obtain ⟨u,t⟩ := (box_spec _ _).injective e
    obtain rfl := OldInduction.old_inj B.H u
    exact ⟨b,t⟩
  rintro ⟨b,rfl⟩
  exact a.value b

theorem fetch (a : Writes D L g) (b : D i) : natAt g i=L i :=
  pick_is ⟨a.value b,fun _ e => (a.read.mp e).2.symm⟩

theorem only {K : B.N→B.O} (a : Writes D L g) (b : Writes D K h)
    (p : ∀ i, D i→L i=K i) : g=h := by
  apply Image.ext B.H.model
  intro z
  rw [a,b]
  exact exists_congr fun i => and_congr_right fun m => by rw [p i m]

theorem change {D' : B.N→Prop} {K : B.N→B.O} (a : Writes D L g)
    (d : ∀ i,D i ↔ D' i) (p : ∀ i, D i→L i=K i) : Writes D' K g := by
  intro z
  rw [a]
  exact exists_congr fun i => by rw [← d i]; exact and_congr_right fun m => by rw [p i m]

theorem row_eq (a : Writes D L g) (q : Hull.row B g i l) :
    D i ∧ l=box (B.number i) (L i) := by
  obtain ⟨e,u,p⟩ := q
  obtain ⟨j,b,rfl⟩ := (a _).mp e
  have k := OldInduction.old_inj B.H ((box_spec _ _).injective p).1
  subst i
  exact ⟨b,rfl⟩

theorem low {δ : Hull.Gate B} (v : Hull.Rich δ) (a : Writes D L g)
    (bd : ∀ i, D i→i<k) : Hull.Low δ g ↔ ∀ i, D i→Hull.Low δ (L i) := by
  constructor
  · exact fun b _ d => (v.lowers b (a.value d)).2
  intro p
  have c : ∀ i z, Hull.row B g i z → Hull.Low δ z := fun i z e => by
    obtain ⟨b,rfl⟩ := a.row_eq e
    exact v.join (v.num i) (p _ b) (box_spec _ _)
  obtain ⟨s,d,e⟩ := v.collect (Hull.row_trace g) c
    (fun _ _ _ p q => (a.row_eq p).2.trans (a.row_eq q).2.symm) k
  suffices s=g by rwa [←this]
  apply Image.ext B.H.model
  intro z
  rw [e]
  constructor
  · exact fun ⟨_,_,m,_⟩ => m
  intro h
  obtain ⟨i,m,rfl⟩ := (a z).mp h
  exact ⟨i,bd _ m,h,_,box_spec _ _⟩

end Writes

#print axioms Writes.low
end
end YNext.Inside.Language
