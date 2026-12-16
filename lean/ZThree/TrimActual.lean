import ZThree.AllParameters

/-! A genuine projection that leaves the new terminal rank in
place. The pending target may be lowered along a closed ray.
Both the old and new numerical codes must be actual codes. -/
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


structure Retain (t : History.TrueArithmetic M) (d s : Obj D) : Prop extends Fold t d s where
  icons : ∀ i, Arith.Moves.on (digits D t) (sheet s) i →
    Icon (digits D t) (sheet d) (sheet s) i i
  places : ∀ i, Arith.Moves.on (digits D t) (sheet s) i → pos s i=pos d i
  maps : ∀ i, Arith.Moves.on (digits D t) (sheet s) i →
    hot (digits D t) (sheet s) i → J s i=J d i

theorem Retain.room (e : Retain t d s) (q : Board t d) (p : RoomFor t c r d) : RoomFor t c r s := by
  refine ⟨?_,?_⟩
  · intro i a
    erw [e.places _ a,(e.icons _ a).slot]
    exact p.ranks _ (e.numeric.sub a)
  intro i a h
  have k := e.recognized.old_hot a h
  have z := p.arrows _ (e.numeric.sub a) k
  erw [e.maps _ a h]
  erw [(e.recognized.previous a h q).1];exact z

theorem Board.graph_owned (b : Board t d) (H : Gauge W K P G) (w : W.has d)
    (n : M.N) : W.has (J d n) := by
  rcases val_prior (Lab.arrows d) (natObj D n) with a|a
  · exact Scope.lower (Scope.lower w b.body.fields.2.1) a
  exact Eq.mp (congrArg W.has a) H.numbers.zero

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Cert.retain (f : Cert v G θ c r d) (e : Plays t H v θ)
    (h : W.has c) (s : Prune A (sheet d) n) (z : Normalize A n)
    (k : ∀ i, Arith.Moves.on A n i → Icon A (sheet d) n i i) :
    ∃ w, Cert v G θ c r w ∧ sheet w=n ∧ Retain t d w := by
  have b := f.paint e h
  have y := f.owned H h
  have u := b.selected _ s.endAt
  have p := k _ s.last
  have l : CanChange t d n (pos d (tip A n)) := .inl ⟨p.slot,p.start,rfl⟩
  obtain ⟨w,_,m,_,j,g⟩ := fold_material f e h (Scope.lower y (b.base.pos_lt s.endAt))
    (b.base.graph_owned H y _) s z l u (keep_tail_graph b s)
  have t' : Retain t d w := by
    refine ⟨j,?_,?_,?_⟩
    · erw [m.code];exact k
    · intro i v
      rcases (j.numeric.bounds _ v).eq_or_lt with rfl|l
      · erw [m.code,m.label]
      exact j.positions _ v l
    intro i v a
    rcases (j.numeric.bounds _ v).eq_or_lt with rfl|l
    · erw [m.code] at a ⊢;exact m.link a
    exact j.relays _ v l a
  exact ⟨w,g _ _ (f.basis h) f.index (t'.room b.base (f.room e h)),m.code,t'⟩

#print axioms Cert.retain
end GapStudy.ThreeSort.Local.Obj.Lab
