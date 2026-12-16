import YNext.GameOrdered

/-! Closed relays transfer the band and bound the digit needed at
the end of a route. An arbitrary lowering of a pending target uses
the same inequalities. -/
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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l : B.O} {i j k r p q : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}


theorem Adj.match_band {W' : Moment B (m+1)}
    (a : Adj U V) (b : Adj W W') (v : U.band=W.band) (p : U.slot=W.slot) :
    V.band=W'.band := by
  rcases a.2 with ⟨c,d,_⟩|⟨c,d,_⟩
  · exact d.symm.trans (v.trans (b.zero (p.symm.trans c)).2.1)
  apply Fin.ext
  exact d.symm.trans ((congrArg (fun i : Fin (m+1) => i.val+1) v).trans
    (b.one (p.symm.trans c)).2.1)

namespace Lawful
variable (a : Lawful m s)
include a

theorem hot_band (r : listed s i) (z : hot B.A (sheet s) i)
    (l : Arith.Moves.edge B.A (sheet s) i j) (c : ¬start B.A (sheet s) j) :
    (stamp m s (e B.A (sheet s) i)).band=(stamp m s j).band :=
  let t := a.link i r z
  ((a.edge _ _ (a.route.link _ r z).source).2 t.cont).match_band
    ((a.edge _ _ l).2 c) t.band t.slot

theorem trail (t : Ray B.A (sheet s) i i j) :
    ¬start B.A (sheet s) i ∧
      (stamp m s i).band=(stamp m s (e B.A (sheet s) j)).band ∧
      (stamp m s i).digit≤(stamp m s (e B.A (sheet s) j)).digit ∧
      ∀ k, Arith.Moves.edge B.A (sheet s) j k → (stamp m s i).digit≤(stamp m s k).digit := by
  have b : Def B.H {Case.Val B} (fun j => Ray B.A (sheet s) i i j →
      ¬start B.A (sheet s) i ∧
      (stamp m s i).band=(stamp m s (e B.A (sheet s) j)).band ∧
      (stamp m s i).digit≤(stamp m s (e B.A (sheet s) j)).digit ∧
      ∀ k, Arith.Moves.edge B.A (sheet s) j k → (stamp m s i).digit≤(stamp m s k).digit) := by
    have a' := selfN B
    inside_form
  refine Case.strong _ b.forget ?_ _ t
  intro j ih v
  obtain ⟨n,g,z⟩ := v.active
  have h := a.route.link _ n g
  have e' := a.link _ n g
  have u (k) (w : Arith.Moves.edge B.A (sheet s) j k) :
      (stamp m s i).digit≤(stamp m s k).digit := by
    have k' := e'.child k w
    rcases z.eq_or_lt with c|c
    · rwa [c]
    have l := v.split a.route h.stack c
    have y := Ray.incoming h.stack a.route
    exact (ih _ (y.lt.trans (h.dest a.route).2.2.2.2) l).2.2.2 _ y |>.trans k'
  rcases v.cases a.route with f|⟨_,f⟩
  · rw [←f] at u ⊢
    exact ⟨e'.cont,rfl,le_rfl,u⟩
  obtain ⟨d,r,_,w⟩ := ih _ h.pLt f
  exact ⟨d,r.trans (a.hot_band f.active.1 f.active.2.1 h.source e'.cont),w _ h.source,u⟩

theorem lowerTo (x : Ray B.A (sheet s) i i j) (y : Ray B.A (sheet s) k k j)
    (l : i≤k) : (stamp m s i).band=(stamp m s k).band ∧
      (stamp m s i).digit≤(stamp m s k).digit := by
  refine ⟨(a.trail x).2.1.trans (a.trail y).2.1.symm,?_⟩
  rcases l.eq_or_lt with rfl|l
  · exact le_rfl
  exact (a.trail (x.split a.route y l)).2.2.2 _ (y.incoming a.route)

theorem dest_band (n : listed s i) (g : hot B.A (sheet s) i) :
    (stamp m s (rho B.A (sheet s) i)).band=(stamp m s (e B.A (sheet s) i)).band :=
  (a.trail (a.route.link _ n g).stack).2.1

theorem ray_owner (t : Ray B.A (sheet s) i i j) :
    (stamp m s i).owner<(stamp m s j).owner :=
  (Moment.owner_le (a.mono (t.info a.route).1 
    (a.route.link _ t.active.1 t.active.2.1).source.right (t.info a.route).2.2.2.1)).trans_lt
      (a.link _ t.active.1 t.active.2.1).early

end Lawful

#print axioms Lawful.trail
#print axioms Lawful.lowerTo
end
end YNext.Inside.Language
