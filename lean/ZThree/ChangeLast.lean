import ZThree.UsableSingle

/-! Raising a terminal exit preserves all the unmarked rows. -/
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

open Terms
variable [_root_.Countable M.R] [_root_.Countable M.F] {β : Obj D}

structure Moved (t : History.TrueArithmetic M) (d s β : Obj D) (o : M.N) : Prop where
  fold : Fold t d s
  code : sheet s=raise (digits D t) (sheet d) (tip (digits D t) (sheet d)) o
  final : tip (digits D t) (sheet s)=tip (digits D t) (sheet d)
  pos : Lab.pos s (tip (digits D t) (sheet s))=β
  zero : Arith.Moves.slot (digits D t) (sheet s) (tip (digits D t) (sheet s))=0
  cold : ¬hot (digits D t) (sheet s) (tip (digits D t) (sheet s))

theorem Cert.promote (a : Cert v G θ c r d) (p : Plays t H v θ) (m : W.has c)
    (b : Workspace v β) (o : (A).N)
    (l : (Arith.Moves.slot A (sheet d) (tip A (sheet d))≠0 ∧
        before (pos d (tip A (sheet d))) β) ∨
      (o≠0 ∧ Arith.Moves.slot A (sheet d) (tip A (sheet d))=0 ∧
        (pos d (tip A (sheet d))=β ∨ before (pos d (tip A (sheet d))) β))) :
    ∃ s, Cert v G θ β (tag D 1) s ∧ Moved t d s β o := by
  let i := tip A (sheet d)
  let u := raise A (sheet d) i o
  have x := (a.paint p m).base.live.1.stem
  have k : Edited A (sheet d) i 0 o 0 0 u := trim_correct x x.top _ _ _ _
  have v' : ¬hot A u i := fun h => k.endAt.hot.mp h rfl
  have j := raise_prune x x.top (l.imp And.left And.left)
  have y : CanChange t d u β := by
    unfold CanChange
    dsimp only
    erw [k.tip]
    by_cases h : Arith.Moves.slot A (sheet d) i=0
    · have q := l.resolve_left fun q => q.1 h
      exact .inr (.inr ⟨h,k.endAt.slot,k.endAt.start.mpr q.1,v',q.2.2⟩)
    exact .inr (.inl ⟨h,k.endAt.slot,v',l.elim And.right (fun q => (h q.2.1).elim)⟩)
  obtain ⟨s,h,z,e,f,g⟩ := fold_material a p m b.present H.numbers.zero j k.canon y b.selected
    (fun q => (v' (k.tip ▸ q)).elim)
  have code : sheet s=u := z.code
  have last := (congrArg (tip A) code).trans k.tip
  have pos : Lab.pos s (tip A (sheet s))=β := by erw [code];exact z.label
  have zero : Arith.Moves.slot A (sheet s) (tip A (sheet s))=0 := by
    erw [last,code];exact k.endAt.slot
  have cold : ¬hot A (sheet s) (tip A (sheet s)) := by erw [last,code];exact v'
  have r : RoomFor t β (tag D 1) s := by
    refine e.room_last H h (tag_mem _ _) ?_ (fun w => (cold w).elim)
    exact .inr ⟨pos,by erw [zero];exact (nat_succ D.B.zero _).mpr (.inr rfl)⟩
  exact ⟨s,g _ _ b (tag_mem _ _) r,f,code,last,pos,zero,cold⟩

#print axioms Cert.promote

theorem Cert.erase (a : Cert v G θ c r d) (p : Plays t H v θ) (m : W.has c)
    (z : Arith.Moves.on A (sheet d) n) :
    ∃ s, Cert v G θ c r s ∧ sheet s=Arith.Moves.erase A (sheet d) n ∧ Retain t d s := by
  have y := (a.paint p m).base.live.1.stem
  have e := trim_correct y z (Arith.Moves.slot A (sheet d) n) (flag A (sheet d) n) 0 0
  have d' := erase_prune y z
  refine a.retain p m d' e.canon ?_
  intro i u
  have q := d'.bounds _ u
  erw [e.tip] at q
  rcases q.eq_or_lt with rfl|l
  · exact ⟨u,e.endAt.slot,e.endAt.start⟩
  have w := (e.early i l).symm
  exact ⟨u,w.slot u,w.start u⟩

theorem Cert.lower (a : Cert v G θ c r d) (p : Plays t H v θ) (m : W.has c)
    (z : Arith.Moves.on A (sheet d) n) (h : hot A (sheet d) n)
    (j : closed A (sheet d) l n) :
    ∃ s, Cert v G θ c r s ∧ sheet s=Arith.Moves.lower A (sheet d) n l ∧ Retain t d s := by
  have y := (a.paint p m).base.live.1.stem
  have e := trim_correct y z (Arith.Moves.slot A (sheet d) n) (flag A (sheet d) n) 1 l
  have d' := lower_prune y z h j
  refine a.retain p m d' e.canon ?_
  intro i u
  have q := d'.bounds _ u
  erw [e.tip] at q
  rcases q.eq_or_lt with rfl|l
  · exact ⟨u,e.endAt.slot,e.endAt.start⟩
  have w := (e.early i l).symm
  exact ⟨u,w.slot u,w.start u⟩

#print axioms Cert.erase
#print axioms Cert.lower
end GapStudy.ThreeSort.Local.Obj.Lab
