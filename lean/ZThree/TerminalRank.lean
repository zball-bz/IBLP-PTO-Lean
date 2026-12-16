import ZThree.CutMaterial

/-! Room may be checked at the last real mark and the pending
map. At a cut whose minimum equals the cut, the last graph of a
supplier is forced to equal the old outgoing graph. -/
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


theorem Paint.edge_rank (p : Paint t v d) (e : edge A (sheet d) m n) :
    RankLt (pos d m) (Arith.Moves.slot A (sheet d) m) (pos d n)
      (natObj D (Arith.Moves.slot A (sheet d) n)) := by
  rcases p.base.edge_rank p.ordered e with h|h
  · exact .inl (h.2.resolve_left (p.actual e.right))
  exact .inr ⟨h.1,(num_lt t _ _).mpr h.2⟩

theorem front_rows (B : Arith.World) : ∀ k d i, Gate B k d →
    0 < i → i ≤ Arith.size B (raw B d) →
    row B (Q B k) i=row B (raw B d) i := by
  apply Arith.transfer (P:=fun B => ∀ k d i, Gate B k d →
    0 < i → i ≤ Arith.size B (raw B d) →
    row B (Q B k) i=row B (raw B d) i)
  · route_form
  intro k d i v l h
  have y := (real_block v).toSetUp
  have m : History.diagram (raw Arith.genuine d) <+: (blockAt k).Q := by
    rw [←y.before]
    apply (real_sub v).trans
    have s := (IBLP.stagePrior (blockAt k).X (y.high (Nat.le_refl _))).1
    unfold IBLP.stage at s
    rw [Nat.sub_self] at s
    exact s
  rw [lt_std] at l
  rw [le_std,Arith.size_std] at h
  rw [row_std,row_std,rowCode,rowCode,Q_std,History.diagram_encode]
  exact congrArg Encodable.encode (IBLP.lineInitial m h l)

theorem SuppliesBoard.fixed (s : SuppliesBoard t d k u) (p : Board t d)
    (a : Board t u) (e : base A k=Arith.Moves.P A k)
    (h : hot A (sheet u) (tip A (sheet u))) :
    J u (tip A (sheet u))=J d (Arith.Moves.q A (sheet d) (Arith.Moves.P A k)) := by
  have y := p.live.1.stem.parent _ s.gate.cut s.gate.pos
  have g := s.supply.pending.mp h
  have f := p.live.1.link _ y.left g
  have z := (zero_bound _ _).trans_lt f.pLt
  have n := s.supply.low.relay _ y.left y.lt g
  have q := s.graphs _ y.left y.lt g
  have l := s.gate.old (y.lt.trans_eq e.symm)
  have m : Arith.Moves.e A (sheet u) (Arith.Moves.φ A k
        (Arith.Moves.q A (sheet d) (Arith.Moves.P A k)))=
      Arith.Moves.e A (sheet d) (Arith.Moves.q A (sheet d) (Arith.Moves.P A k)) := by
    unfold Arith.Moves.e
    erw [l,s.supply.raw,front_rows A _ _ _ s.gate z (p.live.1.stem.bounded _ y.left)]
  erw [s.supply.endAt,←a.one_ray n m]
  exact q

theorem Paint.room_last [_root_.Countable M.R] [_root_.Countable M.F]
    (p : Paint t v d) (H : Gauge W K P G) (w : W.has d) (j : Here r)
    (h : RankLt (pos d (tip A (sheet d))) (Arith.Moves.slot A (sheet d) (tip A (sheet d))) c r)
    (k : hot A (sheet d) (tip A (sheet d)) →
      Held (pos d (Arith.Moves.e A (sheet d) (tip A (sheet d)))) c (J d (tip A (sheet d)))) :
    RoomFor t c r d := by
  refine p.canopy ?_ ?_
  · intro i m
    rcases (p.base.live.1.stem.max _ m).eq_or_lt with rfl|l
    · exact h
    refine RankLt.follow j ?_ h
    rcases p.base.rank p.ordered H w m p.base.live.1.stem.top l with t|t
    · exact .inl (t.2.resolve_left (p.actual p.base.live.1.stem.top))
    exact .inr ⟨t.1,(num_lt _ _ _).mpr t.2⟩
  rintro _ rfl
  exact k

#print axioms front_rows
#print axioms Paint.room_last
end GapStudy.ThreeSort.Local.Obj.Lab
