/-
Proofs adapted from BareGap/Live and BareGap/Issue in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Use internal arithmetic induction to build the full initial segment. No external bound on the width is imposed.
-/
import Carry.OpenSeed

namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {k : ℕ}


namespace Launch
variable {W : Ledger M (k+1) (k+2)} (s : Launch W) {d : N} {z v : N → N}

theorem uses_def (i : Fin (k+1)) (d : N) {a x : N → N} (p : Fn M a) (q : Fn M x) :
    Ad M (fun j => use d i (a j) (x j)) := by
  have r := ((M.K d).lt q).and (p.le q)
  by_cases h : i=Fin.last k
  · exact (r.and (p.lt (M.K d))).of_eq (fun _ => by simp [use,h,and_assoc])
  exact r.of_eq fun _ => by simp [use,h]

theorem active_def (d : N) (p : Fn M z) (q : Fn M v) :
    Ad M (fun j => s.Line d (z j) (v j)) := by
  let out := fun j (i : Fin (k+1)) => ∀ a x, use d i a x → x<z j →
    W.R i.castSucc (M.atIndex (v j) a) (M.atIndex (v j) x) s.p
  let inner := fun j (i : Fin (k+1)) => ∀ a x y, use d i a x → x<y → y<z j →
    W.R i.castSucc (M.atIndex (v j) a) (M.atIndex (v j) x) (M.atIndex (v j) y)
  have ends : Ad M (fun j => ∀ i, out j i) := by
    refine finite ?_
    intro i
    unfold out
    refine M.all ?_
    intro f a hf ha
    refine M.all ?_
    intro g x hg hx
    have c := hf.comp hg
    have e := ha.comp hg
    have w := q.comp c
    exact (uses_def i d e hx).imp ((hx.lt (p.comp c)).imp
      (W.edge_def i.castSucc (w.idx e) (w.idx hx) (M.K _)))
  have body : Ad M (fun j => ∀ i, inner j i) := by
    refine finite ?_
    intro i
    unfold inner
    refine M.all ?_
    intro f a hf ha
    refine M.all ?_
    intro g x hg hx
    refine M.all ?_
    intro j y hj hy
    have c := hf.comp (hg.comp hj)
    have e := ha.comp (hg.comp hj)
    have u := hx.comp hj
    have w := q.comp c
    exact (uses_def i d e u).imp ((u.lt hy).imp ((hy.lt (p.comp c)).imp
      (W.edge_def i.castSucc (w.idx e) (w.idx u) (w.idx hy))))
  have low : Ad M (fun j => ∀ i, i < z j → W.L (M.atIndex (v j) i) s.p) :=
    M.all fun g i => (i.lt (p.comp g)).imp (W.ord_def ((q.comp g).idx i) (M.K _))
  have h := (Board.inc_def W.ord_def p q).and (((M.K d).lt p).and
    (((q.idx (M.K d)).eq (M.K s.tag)).and (low.and (ends.and body))))
  exact h.of_eq fun _ =>
    ⟨fun ⟨a,b,c,l,o,i⟩ => ⟨a,b,c,l,o,i⟩,fun a => ⟨a.order,a.inside,a.mark,a.low,a.out,a.inner⟩⟩

theorem batch {n : N} (l : d<n) : ∃ v, s.Line d n v := by
  have ok : Ad M (fun n => d<n → ∃ v, s.Line d n v) :=
    ((M.K d).lt M.idFn).imp (M.ex (fun p q => s.active_def d p q))
  refine M.ind ok (fun h => ((M.zero d).not_gt h).elim) ?_ n l
  intro i ih h
  rcases M.cleave h with m|rfl
  · obtain ⟨v,r⟩ := ih m
    exact s.grow r
  exact s.zero _

end Launch

namespace Board
variable {B : Board N (k+1)} {W : Ledger M (k+1) (k+2)}
def Load (B : Board N (k+1)) (d z : N) :=
  B.mark z ∧ d<B.width z ∧ B.Shape z ∧ ∀ i a x y, B.edge z i a x y → Launch.use d i a x

theorem Load.live {z d : N} (h : B.Load d z) (s : Launch W) : B.Live W z s.p := by
  obtain ⟨v,q⟩ := s.batch h.2.1
  refine ⟨v,⟨h.1,q.order,?_⟩,q.low⟩
  intro i a x y e
  obtain ⟨_,l,k⟩ := h.2.2.1 _ _ _ _ e
  exact q.inner i a x y (h.2.2.2 _ _ _ _ e) l k
end Board

#print axioms Launch.batch
#print axioms Board.Load.live
end OneY.PairPTO.ACA.Geo.Mixed
