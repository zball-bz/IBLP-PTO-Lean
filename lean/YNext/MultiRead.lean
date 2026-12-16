import YNext.MultiMoment

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}


abbrev Index (B : Case n) [Dimension B] (m : ℕ) := RowRec.Index B.H (dim B) m
def ofIndex (r : Index B m) (j : Fin 3) : Moment B m := ⟨r.target,r.band,toLex r.digits,j⟩

@[simp] theorem at_index (s : Index B m) (j : Fin 3) : (ofIndex s j).index=s := rfl
@[simp] theorem to_index (s : Moment B m) : ofIndex s.index s.slot=s := rfl

theorem index_lt {p q : Moment B m} : p.index<q.index ↔
    p.owner<q.owner ∨ p.owner=q.owner ∧ p.fee<q.fee := by
  have r (a b : Ord B) : RowRec.restore a<RowRec.restore b ↔ a<b := by
    refine ⟨GOne.digit_lt,fun h => ?_⟩
    rcases lt_trichotomy (RowRec.restore a) (RowRec.restore b) with w|w|w
    · exact w
    · have u := congrArg (BoundedDef.place B.H) w
      rw [RowRec.place_restore,RowRec.place_restore] at u
      exact (h.ne u).elim
    exact (h.not_gt (GOne.digit_lt w)).elim
  have e (a b : Ord B) : RowRec.restore a=RowRec.restore b ↔ a=b := by
    refine ⟨fun h => ?_,congrArg _⟩
    simpa only [RowRec.place_restore] using congrArg (BoundedDef.place B.H) h
  have u : RowRec.key p.index<RowRec.key q.index ↔ p.digit<q.digit := by
    constructor
    · rintro ⟨i,l,h⟩
      exact ⟨i,fun j t => (e _ _).mp (l j t),(r _ _).mp h⟩
    rintro ⟨i,l,h⟩
    exact ⟨i,fun j t => (e _ _).mpr (l j t),(r _ _).mpr h⟩
  rw [RowRec.earlier,Moment.fee_lt,←u,RowRec.price,RowRec.price,Prod.Lex.lt_iff]
  rfl

theorem index_eq {p q : Moment B m} : p.index=q.index ↔ p.owner=q.owner ∧ p.fee=q.fee := by
  rw [Moment.same_fee]
  cases p;cases q;simp [Moment.index]

theorem time_index (p q : Moment B m) : p<q ↔
    p.index<q.index ∨ p.index=q.index ∧ p.slot<q.slot := by
  rw [index_lt,index_eq,Moment.lt_fee]
  tauto

def ReadKey (B : Case n) [Dimension B] (Γ : Set (Y→B.U)) (p : Y→Key B) :=
  ∀ i, Place B Γ (fun y => ofLex (p y) i)

structure Seen (B : Case n) [Dimension B] (Γ : Set (Y→B.U)) (a : Y→Moment B m) : Prop where
  owner : Place B Γ (fun y => (a y).owner)
  digit : ReadKey B Γ (fun y => (a y).digit)
  band : ReadFin B Γ (fun y => (a y).band)
  phase : ReadFin B Γ (fun y => (a y).slot)

namespace Seen

theorem comp (h : Seen B Γ τ) {π : Z→Y} (u : Map B.H Δ Γ π) : Seen B Δ (τ ∘ π) :=
  ⟨u.point h.owner,fun i => u.point (h.digit i),fun i => (h.band i).comp π u,
    fun i => (h.phase i).comp π u⟩

theorem fixed (u : Moment B m) : Seen B Γ (fun _ => u) :=
  ⟨Eval.constAxis _,fun _ => Eval.constAxis _,ReadFin.fixed _,ReadFin.fixed _⟩

theorem index (h : Seen B Γ τ) : Local.Var B.H Γ (Moment.index ∘ τ) :=
  ⟨h.owner,h.band,h.digit⟩

theorem at_index {s : Y→Index B m} (v : Local.Var B.H Γ s) (i : Fin 3) :
    Seen B Γ (fun y => ofIndex (s y) i) :=
  ⟨v.target,v.digits,v.band,ReadFin.fixed i⟩

theorem cases (h : Seen B Γ τ) {P : Y→Fin m→Fin 3→Prop}
    (p : ∀ i j, Def B.H Γ (fun y => P y i j)) :
    Def B.H Γ (fun y => P y (τ y).band (τ y).slot) := by
  have d := Def.any B.H (p:=fun i y => (τ y).band=i ∧ ∃ j, (τ y).slot=j ∧ P y i j)
    (fun i => (h.band i).and (Def.any B.H (fun j => (h.phase j).and (p i j))))
  exact d.congr (fun _ => by simp)


end Seen

theorem exMoment {P : Y→Moment B m→Prop}
    (p : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ a : Z→Moment B m, Seen B Δ a → Def B.H Δ (fun z => P (π z) (a z))) :
    Def B.H Γ (fun y => ∃ a, P y a) := by
  have q : Def B.H Γ (fun y => ∃ s : Index B m, ∃ j, P y (ofIndex s j)) := by
    refine Local.exIndex ?_
    intro Z Δ π h s v
    exact Def.any _ fun i => p π h _ (Seen.at_index v i)
  exact q.congr fun _ => ⟨fun ⟨_,_,q⟩ => ⟨_,q⟩,fun ⟨a,w⟩ => ⟨a.index,a.slot,w⟩⟩

theorem allMoment {P : Y→Moment B m→Prop}
    (p : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ a : Z→Moment B m, Seen B Δ a → Def B.H Δ (fun z => P (π z) (a z))) :
    Def B.H Γ (fun y => ∀ a, P y a) :=
  (exMoment (P:=fun y a => ¬P y a) (fun π m a v => (p π m a v).neg)).neg.congr
    (fun _ => by simp)


#print axioms index_lt
#print axioms exMoment
end
end YNext.Inside.Language.Multi
