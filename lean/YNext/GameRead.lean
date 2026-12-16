import YNext.GameBegin

/-! Read the actual diagrams, one complete stair and its next
long row at a time. The first stair is the empty-interior case. -/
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


theorem Platform.next (u : Platform s a) (v : Clear T R s) (z : Game T R)
    (h : stamp m s (tip B.A (sheet s))=crown B b 0) (p : NextBand b c) :
    ∃ f, Clear T R f ∧ Platform f (a+1) ∧ stamp m f (tip B.A (sheet f))=crown B c 0 := by
  have x := u.seat v.1
  obtain ⟨d,l,q,w⟩ := v.add_stair z x h
  have e := u.join_three v.1 l
  have r := u.toLineage.add v.1 q (by rw [l];exact fun g => x.stair.written.start.mp g rfl)
  have y : 0<tip B.A (sheet s) := u.first.lt.trans_le (v.1.stem.max _ u.first.right)
  obtain ⟨f,g,t,o⟩ := w.add_long z e (fun c => (y.ne' c).elim)
    ((q.keep _ v.1.stem.top).trans h) p
  exact ⟨f,o,long_platform r w.1 t g (u.join_table v.1 l),t.tip⟩

theorem Game.build (z : Game T R) (a : ℕ) (e : a+1≤m) :
    ∃ s, Clear T R s ∧ Platform s a ∧
      stamp m s (tip B.A (sheet s))=crown (m:=m) B ⟨a+1,by omega⟩ 0 := by
  induction a with
  | zero => exact first_platform z rfl
  | succ a ih =>
    obtain ⟨s,v,u,h⟩ := ih (by omega)
    exact u.next v z h rfl

theorem read_level (T : Case.Table B) (a : ℕ) (h : 2*(a+2)+1<n) :
    T.good (Arith.diagram B.A (level a)) := by
  obtain ⟨R,z⟩ := game_exists T (a+1) h
  obtain ⟨s,v,u,_⟩ := z.build a le_rfl
  rw [←u.raw_eq];exact v.good

theorem read_band (T : Case.Table B) (d : ℕ) (h : 2*d+7<n) :
    T.good (Arith.diagram B.A (IBLP.Shift.Bands.X d)) :=
  read_level T (d+1) (by omega)

#print axioms Game.build
#print axioms read_band
end
end YNext.Inside.Language
