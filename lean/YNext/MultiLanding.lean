import YNext.MultiPlatform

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
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)
variable {A C : Key B} {b : Fin (m+1)} {d₀ : ℕ}

open Arith.Moves.Siblings

open IBLP (Diagram)
open IBLP.Shift (Road)
open IBLP.Shift.Tiles (root2 Mode)
open IBLP.Shift.Tiles.Mode (wide)
open LongTiles (landing portion)
variable {X : Diagram} {α β : ℕ} {χ : List ℕ} {c : Fin (m+1)}


theorem Platform.seat (p : Platform s X α) (v : Lawful m s) (r : Road X 1 χ α)
    (l : X.length+1=β) (h : proper (landing X α β χ)) :
    ASeat B.A (sheet s) 0 1 (Arith.number B.A χ.length)
      (Arith.diagram B.A (landing X α β χ)) :=
  ⟨LongTiles.stair B.A r l h (sheet s) v.live p.raw_eq p.end_eq p.first,
    v.live,p.red,p.cold,p.root,p.one,p.openPath⟩

omit [Dimension B] in
theorem Platform.next_id (p : Platform s X α) (l : X.length+1=β) :
    nxt B.A (sheet s)=Arith.number B.A β :=
  (LongTiles.numerical B.A X 0 α 0 (sheet s) p.raw_eq p.end_eq).2.trans (congrArg _ l)

omit [Dimension B] in
theorem art_reach {X : Diagram} (A : Arith.World) (h : proper X) :
    Reach A (Arith.diagram A X) := by
  apply Arith.transfer (P:=fun A => Reach A (Arith.diagram A X))
  · unfold Arith.diagram;route_form
  rw [Arith.diagram_std,reach_lit];exact h

omit [Dimension B] in
theorem leading (A : Arith.World) (s i : A.N) (d : ℕ) :
    Reach A (rows d A s i) → Reach A (rows 0 A s i) := by
  induction d with
  | zero => exact id
  | succ d ih =>
    intro h
    exact ih ((Siblings.earlier A s i d : Arith.take A _ _=_) ▸ reach_take _ _ _ h)

theorem Platform.plant (p : Platform s X α) (v : Lawful m s) (r : Road X 1 χ α)
    (l : X.length+1=β) (h : proper (portion X α β d₀ χ))
    (g : sheet d=sealedAt B.A (sheet s) (Arith.diagram B.A (landing X α β χ))) :
    let i := tip B.A (sheet s)
    Plant d₀ B.A (sheet d) i ∧
    rows d₀ B.A (sheet d) i=Arith.diagram B.A (portion X α β d₀ χ) ∧
    nxt B.A (sheet d)=Arith.number B.A (β+1+χ.length) := by
  have u := p.seat v r l (h.prefix (LongTiles.landing_prefix ..))
  have t := u.stair.written
  have a : raw B.A (sheet d)=Arith.diagram B.A (landing X α β χ) := by rw [g,t.rows]
  have x : tip B.A (sheet d)=Arith.number B.A β := by rw [g,t.endAt,p.next_id l]
  obtain ⟨eq,y⟩ := LongTiles.numerical B.A _ α β d₀ (sheet d) a x
  rw [LongTiles.landing_length l,←LongTiles.split,←p.end_eq] at eq
  rw [LongTiles.landing_length l] at y
  have re := eq.symm ▸ art_reach B.A h
  refine ⟨⟨⟨?_,?_,?_,?_,leading _ _ _ _ re⟩,re⟩,eq,y⟩
  · rw [g];exact (u.stair.silent v.live p.cold).ready
  · rw [g,t.endAt,t.slot,p.red,zero_add]
  · rw [g,t.endAt];exact fun z => t.hot.mp z rfl
  rw [g,t.endAt];exact (u.stair.tack v.stem).last

#print axioms Platform.plant
end
end YNext.Inside.Language.Multi
