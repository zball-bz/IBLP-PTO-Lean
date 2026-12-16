import PanelJoin.Receipt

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


variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem cert_Copies (p : Numeric H τ a) (q : Datum H τ x) (r : Datum H τ y) :
    Ground H τ (fun z => Copies t (a z) (x z) (y z)) := by
  unfold Copies
  lab_form

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem cert_Shared (p : Datum H τ x) (q : Datum H τ y) (n : Numeric H τ a) :
    Ground H τ (fun z => Shared t (x z) (y z) (a z)) := by
  have b : Ground H τ (fun z => Arith.Moves.Agrees A (sheet (x z)) (sheet (y z)) (a z) ∧
      ∀ i : (A).N, i<a z → Arith.Moves.on A (sheet (x z)) i →
        hot A (sheet (x z)) i → J (x z) i=J (y z) i) := by lab_form
  exact Ground.cast b fun _ _ =>
    ⟨fun ⟨m,n⟩ => ⟨m,n⟩,fun f => ⟨f.numeric,f.maps⟩⟩

theorem Passage.blue (s : Passage t v d k w) (H : Gauge W K P G) :
    Blue A (sheet d) k (sheet w) := by
  intro i n l m
  have g := s.numeric
  have e := g.src.1.stem.parent _ n l
  have f := (g.src.1.stem.follow _ _ e).resolve_left m
  have x := g.icon e.left
  have y := g.icon n
  have a := s.points _ e.left
  have b := s.points _ n
  have q := a.trans (((s.entry.sorted _ _ e).2 m).trans b.symm)
  have t' := y.slot.trans (f.trans (congrArg _ x.slot.symm))
  rcases (zero_bound A (midLen A k (sheet d) (sheet w) i)).eq_or_lt with r|r
  · exact r.symm
  have v0 := g.arc n l
  have h := v0.head
  have u := v0.atLt g.out.1.stem (by simpa only [zero_add] using Arith.Moves.succ_le.mpr r)
  exact (s.exit.no_room H s.present x.marked y.marked q t' h.right h.lt u).elim

#print axioms Passage.blue

end GapStudy.ThreeSort.Local.Obj.Lab
