import YNext.MultiLanding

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


theorem Platform.advance (p : Platform s X α) (v : Clear T R s) (z : Game T R)
    (r : Road X 1 χ α) (l : X.length+1=β)
    (h : proper (portion X α β (Dimension.extra B) χ))
    (u : stamp m s (tip B.A (sheet s))=crown B b 0) (n : b< c) :
    ∃ f, Clear T R f ∧ Platform f (portion X α β (Dimension.extra B) χ) (β+1+χ.length) ∧
      stamp m f (tip B.A (sheet f))=crown B c 0 := by
  have x := p.seat v.1 r l (h.prefix (LongTiles.landing_prefix ..))
  obtain ⟨d,e,q,w⟩ := v.add_stair z x u
  obtain ⟨t,k,j⟩ := p.plant v.1 r l h e
  have a := p.toLineage.add v.1 q (by rw [e];exact fun g => x.stair.written.start.mp g rfl)
  have y : 0<tip B.A (sheet s) := p.first.lt.trans_le (v.1.stem.max _ p.first.right)
  have f : ¬start B.A (sheet d) (tip B.A (sheet s)) :=
    a.openPath _ t.1.edge.left y t.1.edge.lt.le
  obtain ⟨g,h₀,o,s₀⟩ := w.visible z t y f ((q.keep _ v.1.stem.top).trans u) n
  have i := Siblings.written t.1.live (tip B.A (sheet s)) (Dimension.extra B)
  refine ⟨g,s₀,⟨a.add w.1 o (by rw [h₀];exact fun v => i.start.mp v rfl),?_,?_,?_,?_⟩,o.tip⟩
  · rw [h₀,i.rows,k]
  · rw [h₀,i.endAt,j]
  · rw [h₀,i.endAt];exact i.slot
  rw [h₀];exact added_cold t.1 _

theorem Platform.fitted (p : Platform s X α) (v : Clear T R s) (z : Game T R)
    (r : Road X 1 χ α) (l : X.length+1=β)
    (u : stamp m s (tip B.A (sheet s))=crown B b 0) (k : ℕ)
    (h : proper (X++(wide (Dimension.extra B)).fitted α β χ k)) (a : b.val+k≤m) :
    T.good (Arith.diagram B.A (X++(wide (Dimension.extra B)).fitted α β χ k)) := by
  induction k generalizing s X α β χ b with
  | zero =>
    rw [Mode.fitted,List.append_nil,←p.raw_eq];exact v.good
  | succ k ih =>
    rw [Mode.fitted,←List.append_assoc] at h ⊢
    have step := h.prefix (List.prefix_append _ _)
    let c : Fin (m+1) := ⟨b.val+1,by omega⟩
    obtain ⟨g,d,e,w⟩ := p.advance v z r l step (c:=c) u (Fin.lt_def.mpr (Nat.lt_succ_self _))
    have nr := Mode.fit_road (w:=wide (Dimension.extra B)) r l
    exact ih e d nr (LongTiles.portion_length l) w h (by unfold c;dsimp;omega)

theorem read_F (T : Case.Table B) (s : GapStudy.Window.Supply B.H (dim B)) (h : ℕ) :
    T.good (Arith.diagram B.A (IBLP.op (IBLP.Shift.F (Dimension.extra B+1)) (h+2))) := by
  obtain ⟨R,z⟩ := game_exists T (h+3) s
  obtain ⟨t,v,p,w⟩ := first_platform z (b:=⟨1,by omega⟩) (Fin.lt_def.mpr (Nat.zero_lt_succ _))
  have r : Road root2 1 [] 2 := .last ⟨by decide,le_rfl,rfl⟩
  rw [←LongTiles.formula]
  exact p.fitted (β:=3) v z r rfl w (h+2)
    (by rw [LongTiles.formula];exact (LongTiles.proper_F _).step _) (by change 1+(h+2)≤h+3;omega)

#print axioms Platform.fitted
#print axioms read_F
end
end YNext.Inside.Language.Multi
