import ZThree.PriorRay

/-! A two-point controller. Here the minimum is the pivot and
the graph demanded by the last hot exit is the whole old one.
No reflection across distinct positions is needed. -/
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
variable {R : (digits D t).N} {ψ : Query}
local notation "BL" => Arith.Moves.block A (sheet d) R n
local notation "PI" => pivot A R
local notation "MN" => minPt A R

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Aligned.trim (b : Aligned t d k w) (a : Gate A k (sheet d))
    (p : Plays t H v θ) (q : Paint t v d) (m : W.has c) (e : Cert v G θ c r w) :
    ∃ u, Cert v G θ c r u ∧ Proposal t d k u := by
  have y := e.paint p m
  have g := b.numeric.supply a q.base.live.1 y.base.live.1
  obtain ⟨u,h,j,f⟩ := e.retain p m g.smaller g.canonical g.icon
  have s : Supply A k (sheet d) (sheet u) := by erw [j];exact g.supply
  refine ⟨u,h,a,s,?_,?_⟩
  · intro i v w
    exact (f.places _ (s.low.point i v w).marked).trans (b.points _ v w)
  intro i v k' l
  have g := b.numeric.low.relay _ v k' l
  have a := s.low.relay _ v k' l
  exact (f.ray H y (h.paint p m).base (e.owned H m) (h.owned H m) g a).trans
    (b.graphs _ v k' l)

theorem Proposal.rebind_same (b : Proposal t d k u)
    (p : Plays t H v θ) (q : Paint t v d) (h : W.has d) (m : W.has c)
    (e : Cert v G θ c r u) (z : base A k=Arith.Moves.P A k) :
    ∃ w, Challenge t v G θ d k w := by
  have y := e.paint p m
  have i := b.gate
  have g := q.base.live.1.stem.parent _ i.cut i.pos
  have old := q.given
  
  have j : Here (cutSlot t d k) := nat_mem _ _
  refine b.permit q h p (e.rebound p m
    ⟨Scope.lower h (q.base.pos_lt i.cut),q.selected _ i.cut⟩ j
    (y.room_last H (e.owned H m) j ?_ ?_))
  · erw [b.supply.endAt,b.points _ g.left g.lt,(b.supply.low.point _ g.left g.lt).slot]
    exact q.edge_rank g
  intro active
  have k' := i.old (g.lt.trans_eq z.symm)
  have a := b.supply.pending.mp active
  have w := q.base.live.1.link _ g.left a
  have cap := q.base.live.1.stem.bounded _ g.left
  have l := (zero_bound _ _).trans_lt w.pLt
  have v := b.graphs _ g.left g.lt a
  have pos := b.points _ w.source.right (w.eLt.trans g.lt)
  erw [i.old ((w.eLt.trans g.lt).trans_eq z.symm)] at pos
  have y' := b.supply.low.relay _ g.left g.lt a
  have eq : Arith.Moves.e A (sheet u) (Arith.Moves.φ A k
      (Arith.Moves.q A (sheet d) (Arith.Moves.P A k)))=
      Arith.Moves.e A (sheet d) (Arith.Moves.q A (sheet d) (Arith.Moves.P A k)) := by
    unfold Arith.Moves.e
    erw [k',b.supply.raw,front_rows A _ _ _ i l cap]
  erw [b.supply.endAt,←y.base.one_ray y' eq,v,eq,pos]
  exact old _ _ g a


omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Prior.same (a : Prior t d R n w) (p : Board t d) (q : Literal A R)
    (e : minPt A R=pivot A R) (g : Gate A BL (sheet d)) :
    Aligned t d BL w := by
  refine ⟨a.numeric.twoSide q g p.live e,?_,?_⟩
  · intro i m b
    erw [blockP q] at b
    have v := b.trans_eq e.symm
    erw [g.old (by erw [blockBase q];exact v)]
    exact a.fixed_value q m v
  intro i m b h
  erw [blockP q] at b
  have v := b.trans_eq e.symm
  erw [g.old (by erw [blockBase q];exact v)]
  exact a.fixed_graph p q m b v h

theorem equal_single {j : ℕ} (E : Arena W K j) {H : Gauge W K P E.G}
    (p : Plays t H v θ) (h : W.has c) (a : Cert v E.G θ c r d)
    (u : Usual A (sheet d) R) (e : minPt A R=pivot A R) :
    E.good (Arith.Moves.append A (raw A (sheet d)) R) := by
  refine single_row E p h a ?_
  intro z n w i f
  have y := a.paint p h
  have b := u.gate y.base.live z n
  obtain ⟨s,q,m⟩ := (i.same y.base u.literal e b).trim b p y h f
  exact m.rebind_same p y (a.owned H h) h q
    (by erw [blockBase u.literal,blockP u.literal];exact e)

theorem two_single {j : ℕ} (E : Arena W K j) {H : Gauge W K P E.G}
    (p : Plays t H v θ) (h : W.has c) (a : Cert v E.G θ c r d)
    (u : Arith.Moves.Reach A (Arith.Moves.append A (raw A (sheet d))
      (Arith.Moves.two A (tip A (sheet d)) (nxt A (sheet d))))) :
    E.good (Arith.Moves.append A (raw A (sheet d))
      (Arith.Moves.two A (tip A (sheet d)) (nxt A (sheet d)))) := by
  have b := two_read A (tip A (sheet d)) (nxt A (sheet d))
  exact equal_single E p h a (two_usual (a.paint p h).base.live.1 u) (b.2.2.1.trans b.2.1.symm)

#print axioms two_single
end GapStudy.ThreeSort.Local.Obj.Lab
