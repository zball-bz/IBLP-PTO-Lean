import PanelJoin.Two
import ZThree.LongSingle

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
    {i₀ j₀ k m n l b₀ y₀ x₀ R S V : (digits D t).N}

variable {ψ : Query} {δ β γ : Obj D}


/-! Positions on a family of explicit cells. The reflecting guide
is kept separate from this record so that the same graph can be
used after changing a numerical board. -/
structure RowLabel (t : History.TrueArithmetic M) (d : Obj D) (R : M.N) (c g : Obj D) : Prop where
  numeric : Arith.Moves.Work (digits D t) (sheet d) R
  twins : ∀ x y z, Arith.Moves.Cell (digits D t) R x y z →
    MapsTo g (pos d (pivot (digits D t) R)) c (pos d x) (pos d z)
  closed : ∀ x y z, Arith.Moves.Cell (digits D t) R x y z → Arith.Moves.slot (digits D t) (sheet d) y=0 →
    rayAt d y z=Branch.trim (pos d y) g

def Usable (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ ψ : Query)
    (d : Obj D) (R : M.N) (c g : Obj D) :=
  RowLabel t d R c g ∧
  Guide v G θ ψ (pos d (minPt (digits D t) R)) (pos d (pivot (digits D t) R)) c g
    (exitSlot t d R)

namespace RowLabel
variable (a0 : RowLabel t d R c g)
local notation "I" => pivot A R
local notation "T" => tip A (sheet d)
include a0

theorem paired (y0 : Paint t v d)
    (m0 : Guide v G θ ψ (pos d (minPt A R)) (pos d I) c g (exitSlot t d R)) :
    PairedRow t v G θ ψ d R c g := by
  have l := a0.numeric
  have y := y0.base.live.1
  refine ⟨l.usable y,m0,?_,?_⟩
  · intro i h m u
    obtain ⟨b,z,e⟩ := l.cell y.stem h m u
    erw [(cell_data _ _ _ _ _ _ l.form e).2.2.2.2.2.2]
    exact a0.twins _ _ _ e
  intro i j e h u p
  obtain ⟨b,z,x⟩ := l.cell y.stem e.left h (e.lt.trans_le u)
  have k := y.stem.unique (l.arrows _ _ _ x) e
  subst j
  erw [(cell_data _ _ _ _ _ _ l.form x).2.2.2.2.2.2]
  exact a0.closed _ _ _ x p

theorem follows [_root_.Countable M.R] [_root_.Countable M.F] (p : Paint t v d) (H : Gauge W K P G) (w : W.has d)
    (m0 : Guide v G θ ψ (pos d (minPt A R)) (pos d I) c g (exitSlot t d R)) :
    Fits t d (shortStep A (sheet d) R) c := by
  have a := a0.numeric
  have q := a.arrows _ _ _ a.form.last
  have e := a0.twins _ _ _ a.form.last
  erw [a.parent] at e
  unfold Fits
  erw [(a.writes p.base.live).slot_eq]
  constructor
  · intro h
    rcases e with b|⟨u,_⟩
    · exact trans b.bounds.2 m0.graph
    exact (Obj.irrefl _ (u ▸ p.fresh H w q.left q.right q.lt h)).elim
  intro k
  rcases e with b|⟨_,u⟩
  · exact (Obj.irrefl _ (((p.sorted _ _ q).2 k) ▸ m0.dom b)).elim
  exact u

#print axioms paired
#print axioms follows
end RowLabel

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Usable.single {j : ℕ} (E : Arena W K j) {H : Gauge W K P E.G}
    (u : Usable t v E.G θ ψ d R c g) (e : Plays t H v θ) (b : Answers t v E.G θ ψ)
    (h : W.has c) (q : Cert v E.G θ c (exitSlot t d R) d) :
    E.good (Arith.Moves.append A (raw A (sheet d)) R) :=
  PairedRow.single E (u.1.paired (q.paint e h) u.2) e b h q

theorem works_long {j : ℕ} (E : Arena W K j) {H : Gauge W K P E.G}
    (e : Plays t H v θ) (b : Answers t v E.G θ ψ)
    (h : W.has c) (l : LongOption v E.G θ ψ c) : LongAt t v E.G θ c :=
  fun _ _ q a z => long_single E e b h q a z l

#print axioms Usable.single

end GapStudy.ThreeSort.Local.Obj.Lab

