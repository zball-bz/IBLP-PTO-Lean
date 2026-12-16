import PanelJoin.Fixed
import PanelGrow.Run

namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}


/-! The former board is preserved through its last physical row.
For the image of a growing row this allows many new marked points. -/
structure Along (t : History.TrueArithmetic M) (d s : Obj D) : Prop where
  numeric : Arith.Moves.Agrees (digits D t) (sheet d) (sheet s)
    (nxt (digits D t) (sheet d))
  positions : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → pos s i=pos d i
  relays : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    hot (digits D t) (sheet d) i → J s i=J d i

theorem Along.shared (a : Along t d s) : Shared t d s (nxt A (sheet d)) :=
  ⟨a.numeric,fun _ _ n l => (a.relays _ n l).symm⟩
theorem Joined.along (a : Joined t d s) : Along t d s :=
  ⟨a.numeric.early,a.positions,a.relays⟩

theorem Along.same (a : Along t d s) (h : Board t d) (b : Arith.Moves.on A (sheet d) m) :
    Identical A (sheet d) (sheet s) m :=
  a.numeric.before _ (h.live.1.stem.below b)

theorem Along.refl (d : Obj D) : Along t d d :=
  ⟨Arith.Moves.Agrees.refl ..,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Along.trans (a : Along t d s) (b : Along t s w) (p : Board t d)
    (n : nxt A (sheet d)≤nxt A (sheet s)) : Along t d w := by
  refine ⟨a.numeric.trans (b.numeric.through n),?_,?_⟩
  · intro i h
    exact (b.positions i ((a.same p h).on.mp h)).trans (a.positions i h)
  intro i h y
  have j := a.same p h
  exact (b.relays i (j.on.mp h) ((j.hot h).mp y)).trans (a.relays i h y)

variable {d' w' : Obj D}
namespace Got
variable (m0 : Got t v d k u w) (a0 : Joined t d d') (b1 : Along t w w')
include m0 b1

theorem lower : Copies t k u w' := by
  intro i l h
  have g := m0.numeric
  have z := b1.numeric.before _ (l.trans_le g.boundary)
  have p := z.on.mpr h
  have q := m0.copy i l p
  exact ⟨(b1.positions _ p).trans q.1,fun r =>
    let e := (z.hot p).mpr r
    (b1.relays _ p e).trans (q.2 e)⟩

include a0
theorem bases (h : pos w' (Arith.Moves.φ A k (nxt A (sheet d)))=pos d' (nxt A (sheet d))) :
    OldPoints t d' k w' := by
  intro i a _
  rcases a0.numeric.marked _ a with u|rfl
  · exact (b1.positions _ (m0.numeric.icon u).marked).trans
      ((m0.points _ u).trans (a0.positions _ u).symm)
  exact h

theorem early (i : Arith.Moves.on A (sheet d) m) (l : Arith.Moves.P A k ≤ m)
    (p : hot A (sheet d') m) (e : Board t w') (j : n≤width A k (sheet d') (sheet w') m) :
    ColumnAt t d' k w' m n := by
  have r := m0.numeric
  have q := r.src.1.stem.below i
  have a := m0.prior (l.trans_lt q)
  have z := (a0.numeric.node r.src.1.stem i).hot i |>.mpr p
  have y := r.length a0.numeric.early b1.numeric e.live.1.stem i
  have b := j.trans_eq y
  have f := a.columns m i l z n b
  have h := b.trans (a.numeric.track.distance i l)
  have s := a.numeric.sideBefore i l z (h.trans le_self_add)
  have s' := a.numeric.sideBefore i l z (add_le_add_left h 1)
  have v0 := a.numeric.track.present i l b
  unfold ColumnAt
  dsimp only
  erw [b1.positions _ s.1,b1.positions _ s'.1,b1.positions _ v0,a0.relays _ i z]
  refine ⟨f.1,?_⟩
  intro t0
  have g := ((b1.same m0.exit.base v0).hot v0).mpr t0
  erw [b1.relays _ v0 g]
  exact f.2 g

theorem finish (g : Step A (sheet d') k (sheet u) (sheet w')) (y : Paint t v w')
    (p : pos w' (Arith.Moves.φ A k (nxt A (sheet d)))=pos d' (nxt A (sheet d)))
    (q : hot A (sheet d') (nxt A (sheet d)) →
      ∀ i, i≤width A k (sheet d') (sheet w') (nxt A (sheet d)) →
        ColumnAt t d' k w' (nxt A (sheet d)) i) : Result t v d' k u w' := by
  refine ⟨g,y,m0.lower b1,m0.bases a0 b1 p,?_⟩
  intro i n l z j h
  rcases a0.numeric.marked _ n with old|rfl
  · exact m0.early a0 b1 old l z y.base h
  exact q z j h
end Got

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem cert_Along (p : Datum H τ x) (q : Datum H τ y) :
    Ground H τ (fun z => Along t (x z) (y z)) := by
  have g : Ground H τ (fun z =>
    Arith.Moves.Agrees A (sheet (x z)) (sheet (y z)) (nxt A (sheet (x z))) ∧
    (∀ i, Arith.Moves.on A (sheet (x z)) i → pos (y z) i=pos (x z) i) ∧
    (∀ i, Arith.Moves.on A (sheet (x z)) i → hot A (sheet (x z)) i →
      J (y z) i=J (x z) i)) := by lab_form
  exact Ground.cast g fun _ _ =>
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun v => ⟨v.numeric,v.positions,v.relays⟩⟩

#print axioms Got.finish
#print axioms cert_Along

end GapStudy.ThreeSort.Local.Obj.Lab
