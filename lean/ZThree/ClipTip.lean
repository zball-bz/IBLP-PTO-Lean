import ZThree.SharedHead

/-! Restriction of a pending graph preserves winning when the
closed composite at its destination still has the same range. -/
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

structure Reduced (t : History.TrueArithmetic M) (d h s : Obj D) : Prop where
  same : sheet s=sheet d
  fold : Fold t d s
  exact : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → pos s i=pos d i
  pending : J s (tip (digits D t) (sheet d))=prune h (J d (tip (digits D t) (sheet d)))

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Cert.reduce_tip (m : Cert v G θ c r d) (p : Plays t H v θ) (b : W.has c)
    (z : hot A (sheet d) (tip A (sheet d))) (l : before h c)
    (e : Limited h (rayAt d (rho A (sheet d) (tip A (sheet d))) (tip A (sheet d)))) :
    ∃ s, Cert v G θ c r s ∧ Reduced t d h s := by
  have a := m.paint p b
  have q := m.room p b
  have w := m.owned H b
  have u := a.base.live.1.stem.top
  let i := tip A (sheet d)
  have old := a.relay i u z
  have j := a.base.live.1.link i u z
  have d' := Scope.lower w (a.base.pos_lt u)
  have g := prune_mem (Scope.lower b l) (Scope.lower w (a.base.map_lt u z))
  have y : CanChange t d (sheet d) (pos d i) := .inl ⟨rfl,Iff.rfl,rfl⟩
  have f : SafeTail t d (sheet d) (prune h (J d i)) :=
    fun _ => ⟨old.toSegment.reduced _,prune_subset _ _,
      smaller_outputs (a.base.outputs j.stack) e⟩
  obtain ⟨s,k,v',d₁,q',f'⟩ := fold_material m p b d' g (identical_prune a.base)
    a.base.normal y (a.selected _ u) f
  have pos' (j) (e : Arith.Moves.on A (sheet d) j) : pos s j=pos d j := by
    rcases (a.base.live.1.stem.max _ e).eq_or_lt with rfl|l
    · exact v'.label
    exact v'.recut.below e (by erw [v'.code];exact l)
  have x : RoomFor t c r s := by
    refine d₁.canopy ?_ ?_
    · erw [v'.code]
      intro n h
      erw [pos' n h]
      exact q.ranks n h
    erw [v'.code]
    rintro _ rfl _
    erw [pos' _ j.source.right,v'.link z]
    have t' := q.arrows i u z
    obtain ⟨S,rfl,l',_⟩ := (m.basis b).selected.stage
    exact ⟨(before_ordinal _ _).mpr (prune_inside l'
      ((before_ordinal _ _).mp l) ((before_ordinal _ _).mp t'.1)),t'.2⟩
  exact ⟨s,f' _ _ (m.basis b) m.index x,v'.code,q',pos',v'.link z⟩

#print axioms Cert.reduce_tip

theorem Reduced.keep (m : Reduced t d h s) (H : Gauge W K P G)
    (p : Paint t v d) (q : Board t s) (a : W.has d) (b : W.has s)
    (u : Ray A (sheet d) l y₀ (tip A (sheet d))) (e : rayAt d y₀ (tip A (sheet d))=h) :
    rayAt s y₀ (tip A (sheet d))=h := by
  have j := m.fold.recognized.shared.symm
  erw [m.same] at j
  rw [←e]
  refine j.head p q H a b u (x₀:=l) ?_ ?_ ?_ ?_ ?_
  · erw [m.same];exact u
  · erw [m.same]
  · erw [m.same]
  · erw [m.pending];exact prune_subset _ _
  erw [m.pending]
  exact smaller_outputs (p.base.outputs u) (by erw [e];exact copy_bound _)

#print axioms Reduced.keep
end GapStudy.ThreeSort.Local.Obj.Lab
