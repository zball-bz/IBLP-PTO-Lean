import Carry.Refill

namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good Near)
open Budget (S Track)
open Price (old)
variable {r n m B b c u k i j x y z p l q t w v : ℕ} {D E F G : Scores}
  {f a : ℕ → ℕ} {P Q : ℕ × Scores}

theorem Fund.input (h : Fund r m E t w P) (cu : c<u) (un : u<m)
    (kr : k≤r) (pay : p<E k c u) (l : w≤u) :
    Fund r (m+(u-c)) (update r E c u k p) t w P := by
  obtain ⟨f,d⟩ := h
  have z := d.fits
  refine ⟨f,⟨z.mono,z.stop.trans (Nat.le_add_right ..),z.src,z.tgt.next cu un kr pay,?_,?_⟩,
    d.lo,d.hi,d.stop.trans (Nat.le_add_right ..),?_⟩
  · intro i x y j ir xy yn e
    rw [keep cu ((z.mono yn).trans_le (d.hi.trans l))]
    exact z.read ir xy yn e
  · intro x y xy yn
    rw [keep cu ((z.mono yn).trans_le (d.hi.trans l))]
    exact z.top xy yn
  intro x xn
  rw [keep cu ((z.mono xn).trans_le (d.hi.trans l))]
  exact d.edge xn

theorem thru (h : StrictMono f) (cu : c<u) (x0 : x≤u) :
    slide f c u x=f x := by
  rcases x0.eq_or_lt with e|e
  · subst x;rw [tail_add h cu le_rfl,Nat.sub_sub_self cu.le,Nat.add_sub_of_le (h cu).le]
  exact head _ _ e

theorem Bank.next (h : Bank r B B n m D E P F f) (cu : c<u) (un : u<n) (kr : k≤r)
    (pay : p<D k c u) (ok : 0<B ∨ Near r D k p c) :
    ∃ z G, Kept r m E z G ∧ Safe r (n+(u-c)) z (update r D c u k p) G P := by
  obtain ⟨q,v⟩ := h.model.pay cu un kr pay (Nat.zero_le _) ok
  have a := h.link
  have d := (Budget.SL (B:=B)).mpr cu
  have l := (Budget.SL (B:=B)).mpr un
  obtain ⟨e,j⟩ := a.fee d l kr v.pay v.legal
  have t := a.next d l kr v.pay v.legal
  rw [Budget.width B n cu] at t
  have main := h.model.next cu un kr pay (Nat.zero_le _) v
  have aux := (raw a.tgt (a.mono d) (a.inside l) kr e)
  refine ⟨_,_,.step .refl (a.mono d) (a.inside l) (Nat.lt_succ_of_le kr) e j,
    Bank.pack ⟨main,t,?_⟩⟩
  intro x xn
  by_cases xu : x≤u
  · have v0 := (Budget.SE (B:=B)).mpr xu
    have v1 : slot B x≤S B u := (Nat.le_add_right _ (B+1)).trans v0
    rw [thru a.mono d v1,thru a.mono d v0]
    exact (h.fund (xu.trans un.le)).input (a.mono d) (a.inside l) kr e (a.mono.monotone v0)
  let y := x-(u-c)
  have cx : c<y := by unfold y;omega
  have yn : y≤n := by unfold y;omega
  have ex : x=y+(u-c) := by unfold y;omega
  have a' : S B c<slot B y := by
    have h' := Nat.mul_le_mul_left (B+2) cx
    rw [Nat.mul_succ] at h'
    unfold S slot;omega
  have left : slot B x=old (S B c) (S B u) (slot B y) := by
    rw [Price.old_of_ge a'.le,ex];simp only [slot,S,Nat.mul_add,Nat.mul_sub];omega
  have right : S B x=old (S B c) (S B u) (S B y) := by
    rw [Budget.SP B cu,Price.old_of_ge cx.le,ex]
  rw [left,right,tail a.mono d,tail a.mono d]
  exact (h.fund yn).map aux

theorem Safe.pay (h : Safe r n m D E P) (cu : c<u) (un : u<n) (kr : k≤r)
    (pay : p<D k c u) (ok : test r Q P ∨ Q=P ∧ Near r D k p c) :
    ∃ z G, Kept r m E z G ∧ Safe r (n+(u-c)) z (update r D c u k p) G Q := by
  rcases ok with e|⟨rfl,v⟩
  · obtain ⟨_,_,_,_,q,b⟩ := h.refill e
    obtain ⟨_,_,s,h'⟩ := b.next cu un kr pay (.inl (by decide))
    exact ⟨_,_,Clock.trans q s,h'⟩
  obtain ⟨_,_,b⟩ := h
  exact b.next cu un kr pay (.inr v)

#print axioms Safe.pay
end OneY.PairPTO.Window.Relax.Pocket
