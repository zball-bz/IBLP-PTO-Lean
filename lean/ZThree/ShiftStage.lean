import ZThree.SupplyRoom

/-! Moving literal codes between two old high stages. The top
symbol stays a symbol in these statements. -/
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

variable {v : Generic W K P} {θ : Query} {c r l : Obj D} {k : M.N}

structure FixedLevel (v : Generic W K P) (c : Obj D) : Prop where
  owned : W.has c
  fixed : FixedPos W K c

theorem FixedLevel.space (h : FixedLevel v c) : Workspace v c :=
  ⟨h.owned,v.pos_fixed h.fixed⟩

theorem FixedLevel.opened (h : FixedLevel v c) :
    ∃ S, ordinal S=c ∧ Limit S ∧ counts D < S := h.space.selected.stage

theorem FixedLevel.number (h : FixedLevel v c) (w : Here r) : before r c :=
  trans (earlier w) (earlier h.space.selected.allowed.2)

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem legal_shift (H : Gauge W K P G) (a : FixedLevel v c) (p : before d c)
    (k : Here r) : Visible t v c r d ↔ Visible t v (top D) r d := by
  obtain ⟨S,rfl,_,_⟩ := a.opened
  exact (legal_written t H).same v (.eq 0 0) a.owned a.fixed _
    ((WithinSet.one ((level_order _ _).mpr (a.number k))).bind ((level_order _ _).mpr p))

theorem update_shift (H : Gauge W K P G) (a : FixedLevel v c)
    (p : before d c) (q : before u c) (m : before w c) (j : Here r) :
    Update t v c r d k u w ↔ Update t v (top D) r d k u w := by
  obtain ⟨S,rfl,_,_⟩ := a.opened
  have z := (Datum.var (H:=H) (τ:=OneArg D) (x:=id) rfl).fst.fst.fst.fst
  have h := cert_Update t z (Datum.snd _ _).fst.fst.fst (Datum.snd _ _).fst.fst.digit
    (Datum.snd _ _).fst (Datum.snd _ _)
  have f := (((WithinSet.one ((level_order _ _).mpr (a.number j))).bind
    ((level_order _ _).mpr p)).bind ((level_order _ _).mpr
      (a.number (nat_mem D k)))).bind ((level_order _ _).mpr q)
  have e := h.same v (.eq 0 0) a.owned a.fixed _ (f.bind ((level_order _ _).mpr m))
  dsimp only at e
  erw [digit_num D k] at e
  exact e

theorem move_reply (H : Gauge W K P G) (a : FixedLevel v c) (b : FixedLevel v l)
    (j : Here r) (d' : before d c) (d'' : before d l) (u' : before u c)
    (u'' : before u l) (m : before w c) (q : Update t v c r d k u w) :
    before w l ∧ Update t v l r d k u w := by
  obtain ⟨S,rfl,f,o⟩ := b.opened
  have w' := (before_ordinal _ _).mpr (q.inside H b.owned f o
    ((before_ordinal _ _).mp d'') ((before_ordinal _ _).mp u'') (Scope.lower a.owned m))
  exact ⟨w',(update_shift H b d'' u'' w' j).mpr ((update_shift H a d' u' m j).mp q)⟩

#print axioms legal_shift
#print axioms move_reply
end GapStudy.ThreeSort.Local.Obj.Lab
