import PanelRow.Stable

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


/-! Add one actual label, and propagate the colour to the next
work row. This also covers the case where the centre has the same
position as the pivot and the exit remains cold. -/
structure Insert (t : History.TrueArithmetic M) (d : Obj D) (R : M.N) (c h s : Obj D) : Prop where
  joined : Joined t d s
  code : sheet s=shortStep (digits D t) (sheet d) R
  place : pos s (nxt (digits D t) (sheet d))=c
  link : hot (digits D t) (sheet s) (nxt (digits D t) (sheet d)) →
    J s (nxt (digits D t) (sheet d))=h

theorem Insert.written (a : Insert t d R c h s) (u : Arith.Moves.Work A (sheet d) R)
    (p : Board t d) : Arith.Moves.Exit A (sheet d) R (sheet s) := by
  erw [a.code];exact u.writes p.live

theorem Insert.extra (a : Insert t d R c h s) (u : Arith.Moves.Work A (sheet d) R)
    (p : Board t d) : Extra t c (exitSlot t d R) d s :=
  ⟨a.joined,a.place,by erw [(a.written u p).slot_eq];rfl⟩

theorem Quiet.insert (a : Quiet t c r d s) (h : Obj D) (b : sheet s=shortStep A (sheet d) R) :
    Insert t d R c h s := ⟨a.1.joined,b,a.1.label,fun z => (a.2 z).elim⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem cert_Insert (p : Datum H τ x) (q : Numeric H τ a)
    (m : Datum H τ y) (k : Datum H τ z) {s : X → Obj D} (j : Datum H τ s) :
    Ground H τ (fun w => Insert t (x w) (a w) (y w) (z w) (s w)) := by
  have h : Ground H τ (fun w => Joined t (x w) (s w) ∧
      sheet (s w)=shortStep A (sheet (x w)) (a w) ∧ pos (s w) (nxt A (sheet (x w)))=y w ∧
      (hot A (sheet (s w)) (nxt A (sheet (x w))) →
        J (s w) (nxt A (sheet (x w)))=z w)) := by row_form
  exact Ground.cast h fun _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun f => ⟨f.joined,f.code,f.place,f.link⟩⟩

theorem RowLabel.advance (d0 : RowLabel t d R c g) (b : Insert t d R c h s)
    (H : Gauge W K P G) (wd : W.has d) (ws : W.has s) (pd : Paint t v d) (ps : Board t s)
    (n : NextRow A R S (nxt A (sheet d))) (y : Arith.Moves.Work A (sheet s) S)
    (e : g=Branch.trim (pos d (pivot A R)) h)
    (m : MapsTo h (pos d (center A R)) β (pos d (pivot A R)) c)
    (z : Segment (pos d (center A R)) h) :
    RowLabel t s S β h := by
  have a := d0.numeric
  have q := b.joined
  have w := pd.base.live.1
  have t' := b.written a pd.base
  refine ⟨y,?_,?_⟩
  · intro i j k u
    erw [n.pivot_eq,q.positions _ a.central.right]
    rcases (n.cells _ _ _).mp u with u|⟨rfl,rfl,rfl⟩
    · erw [q.positions _ (a.arrows _ _ _ u).left,q.positions _ (a.twin _ _ _ u).marked]
      rcases d0.twins _ _ _ u with v|⟨r,l⟩
      · erw [e] at v;exact .inl (at_trim.mp v).2
      erw [r,l];exact m
    erw [q.positions _ a.cut,b.place];exact m
  intro i j k u o
  rcases (n.cells _ _ _).mp u with u|⟨rfl,rfl,rfl⟩
  · have p := (a.arrows _ _ _ u).right
    have v := ((q.numeric.node w.stem p).slot p).trans o
    erw [q.ray H pd.base ps wd ws (a.red _ _ _ u v).2,d0.closed _ _ _ u v,
      q.positions _ p,e]
    exact trim_mono_left (pd.nonlater H wd p a.cut (cell_data _ _ _ _ _ _ a.form u).2.2.1)
  have p := a.central.right
  have v := t'.burns.mpr (((q.numeric.node w.stem p).slot p).trans o)
  have k := ps.sole t'.stamp.installed v
  erw [Arith.Moves.e,t'.content a.form.1,b.link v] at k
  erw [q.positions _ p,z.trim_self]
  exact k

#print axioms RowLabel.advance

end GapStudy.ThreeSort.Local.Obj.Lab
