import YNext.GameTranscribe

/-! The visible first edge and the single segment survive both a
sealed stair and the following long row. The hidden end of the
stair is still included in its raw numerical table. -/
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

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)}

open YNext.Inside.Tables (level landing betweenPts)
variable {c : Fin (m+1)} {a : ℕ}


structure Lineage (s : B.O) : Prop where
  root : start B.A (sheet s) 0
  first : edge B.A (sheet s) 0 1
  one : slot B.A (sheet s) 1=1
  openPath : shut B.A (sheet s) 0 (tip B.A (sheet s))

structure Platform (s : B.O) (a : ℕ) : Prop extends Lineage s where
  raw_eq : raw B.A (sheet s)=Arith.diagram B.A (level a)
  end_eq : tip B.A (sheet s)=Arith.size B.A (raw B.A (sheet s))
  red : slot B.A (sheet s) (tip B.A (sheet s))=0
  cold : ¬hot B.A (sheet s) (tip B.A (sheet s))

theorem Lineage.add (p : Lineage s) (v : Lawful m s) (h : Added s d U)
    (e : ¬start B.A (sheet d) (nxt B.A (sheet s))) : Lineage d := by
  have a := h.step
  refine ⟨((a.node v.stem p.first.left).start p.first.left).mp p.root,
    a.keep v.stem p.first,((a.node v.stem p.first.right).slot p.first.right).symm.trans p.one,?_⟩
  rw [a.endAt]
  exact (a.early.shut (v.stem.below v.stem.top) p.openPath).join
    (shut.single h.legal.stem a.last e)

theorem Platform.seat (p : Platform s a) (v : Lawful m s) :
    ASeat B.A (sheet s) 0 1 (Arith.number B.A (betweenPts a).length)
      (Arith.diagram B.A (landing a)) :=
  ⟨Tables.stairs B.A a (sheet s) v.live p.raw_eq p.end_eq p.first,
    v.live,p.red,p.cold,p.root,p.one,p.openPath⟩

theorem Platform.join_table (p : Platform s a) (v : Lawful m s)
    (h : sheet d=sealedAt B.A (sheet s) (Arith.diagram B.A (landing a))) :
    pile B.A (sheet d) (threeRow B.A (sheet d) (tip B.A (sheet s)))=
      Arith.diagram B.A (level (a+1)) := by
  have t := (p.seat v).stair.written
  rw [h,pile,threeRow,t.endAt,nxt,nxt,t.rows,p.end_eq,p.raw_eq]
  exact (Tables.next_code B.A a).1

theorem Platform.join_three (p : Platform s a) (v : Lawful m s)
    (h : sheet d=sealedAt B.A (sheet s) (Arith.diagram B.A (landing a))) :
    Triple B.A (sheet d) (tip B.A (sheet s)) := by
  have u := p.seat v
  have t := u.stair.written
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h];exact (u.stair.silent v.live p.cold).ready
  · rw [h,t.endAt,t.slot,p.red,zero_add]
  · rw [h,t.endAt];exact fun g => t.hot.mp g rfl
  · rw [h,t.endAt];exact (u.stair.tack v.stem).last
  change Reach B.A (pile B.A (sheet d) _)
  rw [p.join_table v h]
  exact (Tables.next_code B.A a).2

theorem long_platform (p : Lineage s) (v : Lawful m s) (t : Added s d U)
    (h : sheet d=longRow B.A (sheet s) i)
    (x : pile B.A (sheet s) (threeRow B.A (sheet s) i)=Arith.diagram B.A (level a)) :
    Platform d a := by
  have w := added v.live (threeRow B.A (sheet s) i) 0 0 0 0
  refine ⟨p.add v t (by rw [h];exact fun u => w.start.mp u rfl),?_,?_,?_,?_⟩
  · rw [h,longRow,w.rows];exact x
  · rw [h,longRow,w.endAt,w.rows,append_size]
  · rw [h,longRow,w.endAt];exact w.slot
  rw [h,longRow,w.endAt];exact fun u => w.hot.mp u rfl

#print axioms Platform.seat
#print axioms Platform.join_three
end
end YNext.Inside.Language
