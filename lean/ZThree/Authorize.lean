import ZThree.ClipTip

/-! The extra range restriction imposed on candidates does
not prevent making a challenge. Given a winning supplier with
the required complete composite maps, restrict its pending map
and use the projection theorem at precisely the same lower rank.
-/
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

structure Proposal (t : History.TrueArithmetic M) (d : Obj D) (k : M.N) (u : Obj D) : Prop where
  gate : Gate (digits D t) k (sheet d)
  supply : Supply (digits D t) k (sheet d) (sheet u)
  points : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → i < Arith.Moves.P (digits D t) k →
    pos u (Arith.Moves.φ (digits D t) k i)=pos d i
  graphs : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → i < Arith.Moves.P (digits D t) k →
    hot (digits D t) (sheet d) i →
    rayAt u (Arith.Moves.e (digits D t) (sheet d) i) (Arith.Moves.φ (digits D t) k i)=J d i

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Proposal.restricted (a : Proposal t d k u) (x : Paint t v d)
    (H : Gauge W K P G) (b : Board t u) (m : W.has u)
    (q : hot A (sheet u) (tip A (sheet u))) :
    Limited (J d (rootParent A k (sheet d)))
      (rayAt u (rho A (sheet u) (tip A (sheet u))) (tip A (sheet u))) := by
  have e := x.base.live.1.stem.parent _ a.gate.cut a.gate.pos
  have u' := a.supply.pending.mp q
  have s := x.base.live.1.link _ e.left u'
  have k' := a.supply.low.relay _ e.left e.lt u'
  have v' := b.live.1.link _ b.live.1.stem.top q
  have r := v'.stack
  change Ray A _ _ _ _ at r
  erw [a.supply.dest q,a.supply.endAt] at r ⊢
  have f := b.range_split H m r k' (s.dest x.base.live.1).2.2.2.1
  erw [a.graphs _ e.left e.lt u'] at f
  intro i j p
  obtain ⟨z,v⟩ := f p
  exact v.bounds.2

theorem Proposal.cleared (a : Proposal t d k u) (x : Paint t v d)
    (H : Gauge W K P G) (p : Paint t v u) (b : Board t s) (m : W.has u) (z : W.has s)
    (k' : Reduced t u (J d (rootParent A k (sheet d))) s) :
    SuppliesBoard t d k s := by
  have e := x.base.live.1.stem.parent _ a.gate.cut a.gate.pos
  refine ⟨a.gate,by erw [k'.same];exact a.supply,?_,?_,?_⟩
  · intro i h l
    exact (k'.exact _ (a.supply.low.point i h l).marked).trans (a.points i h l)
  · intro i h l q
    have r := a.supply.low.relay _ h l q
    have g := a.graphs _ h l q
    rcases (x.base.live.1.stem.tight _ _ i e h l).eq_or_lt with f|f
    · subst i
      unfold Rejoin at r
      erw [←a.supply.endAt] at r g ⊢
      exact k'.keep H p b m z r g
    have y := k'.fold.recognized.shared.symm
    erw [k'.same] at y
    have l' := (a.gate.strict h e.left f).trans_eq a.supply.endAt.symm
    exact (y.ray p.base b H m z r l').symm.trans g
  intro _
  erw [k'.same,k'.pending]
  exact limited_prune _ _

theorem Proposal.permit (a : Proposal t d k u) (x : Paint t v d) (m : W.has d)
    (p : Plays t H v θ) (b : Cert v G θ (cutAt t d k) (cutSlot t d k) u) :
    ∃ s, Challenge t v G θ d k s := by
  have y := Scope.lower m (x.base.pos_lt a.gate.cut)
  by_cases e : hot A (sheet u) (tip A (sheet u))
  · have r := x.base.live.1.stem.parent _ a.gate.cut a.gate.pos
    have k' := x.given _ _ r (a.supply.pending.mp e)
    have v' := b.paint p y
    have m' := b.owned H y
    obtain ⟨s,t,h⟩ := b.reduce_tip p y e k'.1 (a.restricted x H v'.base m' e)
    exact ⟨s,a.cleared x H v' (t.paint p y).base m' (t.owned H y) h,t⟩
  exact ⟨u,⟨a.gate,a.supply,a.points,a.graphs,fun q => (e q).elim⟩,b⟩

#print axioms Proposal.permit
end GapStudy.ThreeSort.Local.Obj.Lab
