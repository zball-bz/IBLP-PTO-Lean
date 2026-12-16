import YNext.LimitedRows

/-! A previous block of the long row has the same terminal
price and no pending link. This supplies the bound required for
vertical or horizontal return. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)}

variable {H : Moment B (m+1)}


theorem Clear.bounded_three (a : Clear T R s) (z : CapGame T R H) (p : Triple B.A (sheet s) i)
    (o : i=0 → start B.A (sheet s) i) (u : stamp m s i=crown B b 0)
    (budget : stamp m s (tip B.A (sheet s))<H) :
    T.good (append B.A (raw B.A (sheet s)) (threeRow B.A (sheet s) i)) := by
  let r := threeRow B.A (sheet s) i
  have t := threeWay p.edge p.slot p.cold
  obtain ⟨l,e,y,_⟩ := three_read B.A i (tip B.A (sheet s)) (nxt B.A (sheet s))
  apply a.bounded_single z (three_usual a.1.route p.edge p.slot p.reach)
  intro j d h v k
  let K := block B.A (sheet s) r j
  let x := prev B.A K i
  have hi := h.1.point p.edge.left
  have hp := h.1.point p.edge.right
  have q := h.1.last l (fun e => (p.cold e).elim)
  have adj : edge B.A (sheet d) x (tip B.A (sheet d)) := by
    rw [q]
    exact a.1.clone v.1 p.edge p.slot hi.marked hp.marked
      (h.1.strict p.edge.left p.edge.right p.edge.lt) (h.2 _ p.edge.left) (h.2 _ p.edge.right)
  have root (f : x=0) : start B.A (sheet d) x := by
    apply hi.start.mpr
    apply o
    refine le_antisymm ?_ (zero_bound B.A i)
    exact le_of_not_gt fun g =>
      ((h.1.strict a.1.stem.root p.edge.left g).trans_eq f).not_ge (zero_bound _ _)
  have a₀ : flag B.A (sheet s) (minPt B.A r)≠0 ↔ start B.A (sheet d) x := by
    unfold r threeRow
    rw [y];exact hi.start.symm
  have within : Under H d := Under.of_last v.1
    (by rw [q,h.2 _ p.edge.right];exact budget) (fun f => (h.cold p.cold f).elim)
  obtain ⟨f,m₀,m₁,m₂,m₃⟩ := v.long_under z within adj
    (by rw [q,hp.slot];exact p.slot) (h.cold p.cold) root a₀ ((h.2 _ p.edge.left).trans u)
  have t₀ : tip B.A (sheet d)=φ B.A K i := by
    have g := t.image_tip l k h.1
    rw [y] at g;exact g
  refine ⟨f,z.call ⟨k,?_,?_⟩ a.1 m₁ (by rw [blockP l,e];exact budget.le)⟩
  · rw [m₀];exact t.supply a.1.route l k h.1 a.1.live
  intro b n b₀
  rw [blockP l,e] at b₀
  rcases (a.1.stem.tight _ _ _ p.edge n b₀).eq_or_lt with e₀|e₀
  · subst b
    exact ((congrArg (stamp m f) t₀.symm).trans m₂).trans (h.2 _ p.edge.left)
  have l₀ : b<minPt B.A r := e₀.trans_eq y.symm
  have fix := h.1.fixed l l₀
  have s₀ := h.1.strict n p.edge.left e₀
  have w := (h.1.point n).marked
  rw [fix] at s₀ w
  rw [k.old (i:=b) (by rw [blockBase l];exact l₀),m₃ _ w s₀,h.fixed l n l₀]


theorem limited_two (z : CapGame T R H) (a : Clear T R s) (t : PairRow B.A (sheet s))
    (v : U.slot=1) (bound : U≤H) (e : sheet d=paired B.A (sheet s)) (w : Added s d U) :
    Clear T R d := by
  let X := fun d : B.O => ∃ s, Clear T R s ∧ PairRow B.A (sheet s) ∧
    sheet d=paired B.A (sheet s) ∧ Added s d U
  have h : Internal X := by
    apply z.internal
    intro Y Γ u p q
    unfold X
    game_form
  refine clear_of h ⟨s,a,t,e,w⟩ w.legal ?_ ?_
  · rintro d ⟨s,a,t,e,w⟩
    rw [Good,e,(added t.live _ _ _ _ _).rows]
    apply a.bounded_two z t
    have h := w.legal.advance w.step.last
    rw [w.keep _ a.1.stem.top,w.placed] at h
    exact h.le.trans bound
  rintro d ⟨s,a,t,e,w⟩ k g c
  obtain ⟨f,r⟩ := w.limited_receive a z c
  have m₀ := c.1.1
  have n := c.1.2.1
  rw [e] at m₀ n
  have l := t.receive m₀ r.receipt
  have b : Adj (stamp m f (tip B.A (sheet f))) U := by
    have y := (w.legal.edge _ _ w.step.last).2 (by
      rw [e];exact fun h => (added t.live _ _ _ _ _).start.mp h rfl)
    rw [w.keep _ a.1.stem.top,w.placed] at y
    rw [r.ends t.cold];exact y
  obtain ⟨l₀,u,v⟩ := add_two r.result.1 l b v
  refine ⟨l₀,r.silent w v (by rw [e];exact t.silent.idle) ?_,f,r.result,l,u,v⟩
  rw [e,u];exact t.step m₀ r.receipt n r.low

theorem Clear.two_under (a : Clear T R s) (z : CapGame T R H) (t : PairRow B.A (sheet s))
    (u : Adj (stamp m s (tip B.A (sheet s))) U) (v : U.slot=1) (bound : U≤H) :
    ∃ d, sheet d=paired B.A (sheet s) ∧ Added s d U ∧ Clear T R d := by
  obtain ⟨d,e,h⟩ := Language.add_two a.1 t u v
  exact ⟨d,e,h,limited_two z a t v bound e h⟩


#print axioms Clear.bounded_three
#print axioms Clear.two_under
end
end YNext.Inside.Language
