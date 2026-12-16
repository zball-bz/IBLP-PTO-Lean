import YNext.Shrink

/-! Operational forms of the terminal changes. The cold endpoint
observation is valid with no bound whatever on earlier bands. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}


namespace Clear
variable (w : Clear T R s) (a : Game T R)
include w a

theorem restart (p : listed s i) (v : Origin U) (l : (stamp m s i).owner<U.owner) :
    ∃ d, sheet d=raise B.A (sheet s) i 1 ∧ Cut m s d ∧
      stamp m d (tip B.A (sheet d))=U ∧ Clear T R d := by
  have t := trim_correct w.1.stem p 0 1 0 0
  have b : ¬hot B.A (raise B.A (sheet s) i 1) i := fun z => t.endAt.hot.mp z rfl
  obtain ⟨d,e,q,h⟩ := new_cut (U:=U) w.1 (raise_prune w.1.stem p (.inr (pos_one B.A).ne')) t.canon
    (by rw [t.tip];exact .inr ⟨b,t.endAt.slot,v.2.2,.inl ⟨t.endAt.start.mpr (pos_one B.A).ne',l,v⟩⟩)
  exact ⟨d,e,q,h,q.clear a w⟩

theorem promote (p : listed s i) (v : (stamp m s i).slot=1)
    (l : Promote (stamp m s i) U) (u : U.slot=0) :
    ∃ d, sheet d=raise B.A (sheet s) i 0 ∧ Cut m s d ∧
      stamp m d (tip B.A (sheet d))=U ∧ Clear T R d := by
  have h := (w.1.tone p).one.mp v
  have c : slot B.A (sheet s) i≠0 := h.trans_ne (pos_one B.A).ne'
  have z : 0< i := lt_of_le_of_ne (zero_bound B.A _) (fun e => c (by rw [←e,w.1.stem.first]))
  have t := trim_correct w.1.stem p 0 0 0 0
  have b : ¬hot B.A (raise B.A (sheet s) i 0) i := fun z => t.endAt.hot.mp z rfl
  obtain ⟨d,e,q,y⟩ := new_cut (U:=U) w.1 (raise_prune (o:=0) w.1.stem p (.inl c)) t.canon
    (by rw [t.tip];exact .inr ⟨b,t.endAt.slot,u,
      .inr ⟨fun y => t.endAt.start.mp y rfl,fun y => c (w.1.stem.begins _ p y),z,l⟩⟩)
  exact ⟨d,e,q,y,q.clear a w⟩

theorem increase (c : ¬hot B.A (sheet s) (tip B.A (sheet s)))
    (v : (stamp m s (tip B.A (sheet s))).slot=0)
    (l : Promote (stamp m s (tip B.A (sheet s))) U) (u : U.slot=0) :
    ∃ d, sheet d=sheet s ∧ Cut m s d ∧ stamp m d (tip B.A (sheet d))=U ∧ Clear T R d := by
  have z : ¬(tip B.A (sheet s)=0 ∨ start B.A (sheet s) (tip B.A (sheet s))) := by
    intro h
    have e := l.2.2.trans_le U.below
    rw [((w.1.node _ w.1.stem.top).2 h).2.1,l.1] at e
    exact (lt_irrefl _ e)
  have k : 0<tip B.A (sheet s) :=
    lt_of_le_of_ne (zero_bound B.A _) (fun e => z (.inl e.symm))
  have b := fun t => z (.inr t)
  exact w.change_last a (.inr ⟨c,(w.1.tone w.1.stem.top).zero.mp v,u,.inr ⟨b,b,k,l⟩⟩)

end Clear
#print axioms Clear.increase
#print axioms Clear.promote
#print axioms Clear.restart
end
end YNext.Inside.Language
