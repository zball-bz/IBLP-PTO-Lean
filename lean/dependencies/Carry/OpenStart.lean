/-
Proofs adapted from BareGap/Issue in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Initialize an internally variable number of slots before a single moving threshold, and use the threshold as the starting fee.
-/
import Carry.OpenLedger
import OneYTruth.BareGap.Fibre

namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {k : ℕ}


/-- A price ω below the left label. The slot after the last dynamic
band is never used. -/
structure Launch (W : Ledger M (k+1) (k+2)) where
  tag : N
  p : N
  E : N
  lo : W.L tag p
  hi : W.L p E
  init : W.R (Fin.last k).castSucc tag p E
  lower : ∀ i : Fin (k+1), i ≠ Fin.last k → W.R i.castSucc p p E
  prior : ∀ d, ∃ v, Inc M W.L d v ∧ ∀ i, i < d → W.L (M.atIndex v i) tag

namespace Launch
variable {W : Ledger M (k+1) (k+2)} (s : Launch W) {d n v : N}

def use (d : N) (i : Fin (k+1)) (a x : N) :=
  d<x ∧ a≤x ∧ (i = Fin.last k → a<d)

/-- The slots before d supply the prices. The d-th entry is reserved
and no outgoing edge is required from this prefix. -/
structure Line (d n v : N) : Prop where
  order : Inc M W.L n v
  inside : d<n
  mark : M.atIndex v d = s.tag
  low : ∀ i, i<n → W.L (M.atIndex v i) s.p
  out : ∀ (i : Fin (k+1)) a x, use d i a x → x<n →
    W.R i.castSucc (M.atIndex v a) (M.atIndex v x) s.p
  inner : ∀ (i : Fin (k+1)) a x y, use d i a x → x<y → y<n →
    W.R i.castSucc (M.atIndex v a) (M.atIndex v x) (M.atIndex v y)

theorem zero (d : N) : ∃ v, s.Line d (M.S d) v := by
  obtain ⟨u,t,l⟩ := s.prior d
  obtain ⟨v,o,h,e⟩ := Start.snoc (W:=W) t l
  refine ⟨v,o,M.lt_next d,h,?_,?_,?_⟩
  · intro i p
    rcases M.cleave p with m|rfl
    · rw [e _ m]; exact W.trans (l _ m) s.lo
    rw [h]; exact s.lo
  · intro i a x c q
    exact ((M.lt_next_iff.mp q).not_gt c.1).elim
  · intro i a x y c p q
    exact ((M.lt_next_iff.mp q).not_gt (c.1.trans p)).elim

theorem grow (q : s.Line d n v) : ∃ w, s.Line d (M.S n) w := by
  obtain ⟨f,o,p,h⟩ := Start.snoc (W:=W) q.order (x := s.p) q.low
  have low : ∀ i, i < M.S n → W.L (M.atIndex f i) s.E := by
    intro i l
    rcases M.cleave l with t|rfl
    · rw [h i t]
      exact W.trans (q.low i t) s.hi
    rw [p]; exact s.hi
  obtain ⟨g,j,t,u⟩ := Start.snoc (W:=W) o low
  have a := (u n (M.lt_next n)).trans p
  have b (i) (l : i < n) := (u i (l.trans (M.lt_next n))).trans (h i l)
  have tag := (b _ q.inside).trans q.mark
  have paid : W.R (Fin.last k).castSucc (M.atIndex g d) (M.atIndex g n) (M.atIndex g (M.S n)) := by
    rw [a,t,tag]; exact s.init
  obtain ⟨w,rp⟩ := W.reply q.inside.le (M.lt_next n) j paid
  refine ⟨w,rp.order,q.inside.trans (M.lt_next n),(rp.same q.inside).trans tag,?_,?_,?_⟩
  · intro i l
    rw [←a]; exact rp.bound l
  · intro i z x hz l
    rcases M.cleave l with m|rfl
    · have zm := hz.2.1.trans_lt m
      rw [rp.same m,rp.same zm,b _ m,b _ zm]
      exact q.out i z x hz m
    have cost : Cheap (k+1) i.castSucc z (Fin.last k).castSucc d := by
      by_cases f : i=Fin.last k
      · exact .inr ⟨by rw [f],i.isLt,hz.2.2 f⟩
      exact .inl (show i < Fin.last k from lt_of_le_of_ne (Fin.le_last _) f)
    rw [←a]
    apply rp.ends hz.2.1 l cost
    by_cases f : i=Fin.last k
    · have h := hz.2.2 f
      subst i
      exact W.weaken (fun _ => .inr (j h (q.inside.trans ((M.lt_next x).trans (M.lt_next _))))) paid
    have lt := hz.2.1
    apply W.weaken (fun _ => lt.eq_or_lt.imp (congrArg _) fun e => j e ((M.lt_next x).trans (M.lt_next _)))
    rw [a,t]; exact s.lower i f
  intro i z x y hz l m
  apply rp.inner hz.2.1 l m
  have xn := l.trans_le (M.lt_next_iff.mp m)
  rw [b _ (hz.2.1.trans_lt xn),b _ xn]
  rcases M.cleave m with yn|rfl
  · rw [b _ yn]; exact q.inner i z x y hz l yn
  rw [a];exact q.out i z x hz l

end Launch
#print axioms Launch.grow
end OneY.PairPTO.ACA.Geo.Mixed
