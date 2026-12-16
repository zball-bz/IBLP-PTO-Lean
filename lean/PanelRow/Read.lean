import PanelRow.Label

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

variable [_root_.Countable M.R] [_root_.Countable M.F]


/-! Simultaneous transport across each old paired column, including
at the cut and at a newly inserted red point. -/
structure ReadRow (t : History.TrueArithmetic M) (v : Generic W K P)
    (d : Obj D) (R k : M.N) (w c g : Obj D) : Prop where
  entry : RowLabel t d R c g
  paid : Passage t v d k w
  scan : Scan (digits D t) (sheet d) R k (sheet w)

theorem RowLabel.read (a0 : RowLabel t d R c g) (b : Passage t v d k w)
    (H : Gauge W K P G) (x : sheet s=shortStep A (sheet d) R) (p : Paint t v s)
    (q : Gate A k (sheet s)) : ReadRow t v d R k w c g := by
  have l := p.base.live
  erw [x] at l q
  have e := a0.numeric.writes b.entry.base.live
  exact ⟨a0,b,a0.numeric.scan e.tack l q b.numeric (b.blue H)
    (e.content a0.numeric.form.1)⟩

namespace ReadRow
variable (a0 : ReadRow t v d R k w c g)
local notation "B" => baseRow A k (sheet d)
local notation "N" => midLen A k (sheet d) (sheet w)
local notation "F" => part A k (sheet d) (sheet w)
local notation "Z" => Arith.Moves.φ A k
include a0

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem same :
    pos w (minPt A B)=pos d (minPt A R) ∧ pos w (pivot A B)=pos d (pivot A R) ∧
    exitSlot t w B=exitSlot t d R := by
  have x := (a0.scan.fixed (zero_bound _ _)).1
  change minPt A B=_ at x
  refine ⟨?_,?_,by unfold exitSlot;erw [a0.scan.slot_eq]⟩
  · erw [x];exact a0.paid.points _ a0.entry.numeric.first
  erw [a0.scan.piv];exact a0.paid.points _ a0.entry.numeric.cut

variable (H : Gauge W K P G)
include H

theorem image (x : Arith.Moves.Cell A R x₀ y₀ b₀) (h : j₀≤N y₀) :
    MapsTo g (pos w (pivot A B)) c (pos w (F y₀ j₀)) (pos w (Z b₀+j₀)) := by
  have e := a0.entry.numeric.arrows _ _ _ x
  have q := a0.paid
  rcases (zero_bound A j₀).eq_or_lt with e0|l
  · erw [←e0,part,at_zero,e.qeq,add_zero,a0.same.2.1,q.points _ e.left,
      q.points _ (a0.entry.numeric.twin _ _ _ x).marked]
    exact a0.entry.twins _ _ _ x
  obtain ⟨b,h0,y⟩ := a0.scan.wide x (fun f => l.not_ge (h.trans_eq f))
  have r := (a0.entry.numeric.red _ _ _ x b).2
  have z := (q.prior y).column (H:=H) r h0 l h
  erw [a0.entry.closed _ _ _ x b] at z
  exact .inl (at_trim.mp z).2

theorem graph (x : Arith.Moves.Cell A R x₀ y₀ b₀) (h : j₀≤N y₀)
    (o : Arith.Moves.slot A (sheet w) (F y₀ (j₀+1))=0) :
    rayAt w (F y₀ (j₀+1)) (Z b₀+j₀)=Branch.trim (pos w (F y₀ (j₀+1))) g := by
  have b := a0.scan.slot_old x h o
  have a := a0.entry.closed _ _ _ x b
  have r := (a0.entry.numeric.red _ _ _ x b).2
  have q := a0.paid
  have y := r.info q.numeric.src.1
  rcases lt_or_ge y₀ (base A k) with l|l
  · have m := q.numeric.narrow y.1 y.2.1 l
    have p0 := le_antisymm h (m.trans_le (zero_bound _ _))
    erw [p0,Reply.partEnd,q.numeric.verified.old l,m,add_zero,q.fixed_graph H r l,
      q.fixed_pos y.1 l,a]
  erw [q.paid H r l h o,a]
  refine trim_mono_left ?_
  erw [←q.points _ y.1]
  have u := q.numeric.arc y.1 y.2.1
  apply q.exit.nonlater H q.present (u.step h).right (q.numeric.icon y.1).marked
  rcases h.eq_or_lt with j|j
  · exact j.symm ▸ (Reply.partEnd A k (sheet d) (sheet w) y₀).le
  exact (u.atLt q.numeric.out.1.stem (Arith.Moves.succ_le.mpr j)).le

theorem label : RowLabel t w B c g := by
  refine ⟨a0.scan.top,?_,?_⟩
  · intro i j l m
    obtain ⟨x,y,z,j',h,l,rfl,rfl,rfl⟩ := a0.scan.decode m
    exact a0.image (H:=H) h l
  intro i j l m
  obtain ⟨x,y,z,j',h,l,rfl,rfl,rfl⟩ := a0.scan.decode m
  exact a0.graph (H:=H) h l

theorem usable (u : Usable t v G θ ψ d R c g) : Usable t v G θ ψ w B c g := by
  refine ⟨a0.label (H:=H),?_⟩
  erw [a0.same.1,a0.same.2.1,a0.same.2.2]
  exact u.2

#print axioms usable
end ReadRow

end GapStudy.ThreeSort.Local.Obj.Lab

