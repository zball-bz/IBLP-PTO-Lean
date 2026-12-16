import Carry.Leading

/-! Keeping a large prefix gives a matching ordinal SUM lower bound.
No meter token is spent until we start on this prefix. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Ordinal
open scoped Ordinal
variable {r n H K t : ℕ} {D E : Scores} {f : ℕ → ℕ}
  {I : Type} {L : I → I → Prop} {s : I} {α : Ordinal.{0}} {P Q : ℕ × Scores}

theorem add (w : Acc (test r) P)
    (v : Acc (step r) Q) (u : Acc (Meter.move L r) (s,Q)) (h : Acc L s)
    (b : α≤Cap.rank false r H t) (z : ω*α≤h.rank)
    (e : Lead r H t P.1 Q.1 P.2 Q.2 f) :
    α+w.rank≤u.rank := by
  induction w generalizing Q f with
  | intro a g ih =>
    have j := b.trans (e.avail v).le
    rw [Acc.rank_eq]
    cases isEmpty_or_nonempty {y // test r y a} with
    | inl l => simpa using Meter.horizon v h u j z
    | inr l =>
      rw [(isNormal_add_right _).map_iSup bddAbove_of_small,Ordinal.iSup_le_iff]
      rintro ⟨⟨n,D⟩,p⟩
      obtain ⟨m,F,k,step,next⟩ := e.pass p
      have q := Meter.preserved (L:=L) s step
      rw [show ∀ β, α+Order.succ β=Order.succ (α+β) from fun β => (add_assoc α β 1).symm]
      exact Order.succ_le_iff.mpr
        ((ih (n,D) p (v.inv (Relax.sub step)) (u.inv q) next).trans_lt (u.rank_lt_of_rel q))

theorem surplus (r H : ℕ) (h : Acc L s) (b : α<cost r (H+2)) (z : ω*α≤h.rank) :
    α+fixed r (H+2) ≤ Meter.rank L r (H+2) s := by
  rw [Cap.free_lub] at b
  obtain ⟨t,y⟩ := Ordinal.lt_iSup_iff.mp b
  let v := acc r (H+2)
  let u := Meter.access (L:=L) v s
  rw [limit,(isNormal_add_right _).map_iSup bddAbove_of_small,Ordinal.iSup_le_iff]
  intro n
  obtain ⟨m,F,k,step,next⟩ := fill r H t n
  have q := Meter.preserved (L:=L) s step
  exact (add (capAcc r H n) (v.inv (Relax.sub step)) (u.inv q) h y.le z next).trans
    (u.rank_lt_of_rel q).le

theorem excess (r H K : ℕ) (l : fixed (r+1) (H+2)<cost (r+1) (K+2)) :
    fixed (r+1) (H+2)+fixed (r+1) (K+2) ≤ Meter.entry (r+1) (K+2) (H+2) :=
  surplus _ _ (accTest (acc (r+1) (H+2))) l (Pause.fixed_point r H).le

#print axioms add
#print axioms excess
end OneY.PairPTO.Window.Relax.Pocket
