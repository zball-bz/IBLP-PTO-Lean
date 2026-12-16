import Carry.ClockRank

/-!
Use any auxiliary well-founded relation as a meter. Ordinary and
one-neighbour payments are free; all other payments must decrease
the meter once during preparation. It is never reset by a trim.
-/
namespace OneY.PairPTO.Window.Relax.Meter
open Neighbour (Near)
open Ordinal
variable {I : Type} {L : I → I → Prop}
  {r n m H B : ℕ} {D E F : Scores} {x y : I} {P Q : ℕ × Scores}

inductive Script {I : Type} (L : I → I → Prop) (r : ℕ) (x : I) (n : ℕ) (D : Scores) :
    I → ℕ → Scores → Prop
  | refl : Script L r x n D x n D
  | more {d j : I} {m : ℕ} {E : Scores} {c u k p : ℕ} :
      Script L r x n D d m E → c<u → u<m → k≤r → p<E k c u →
      (L j d ∨ j=d ∧ Near r E k p c) →
      Script L r x n D j (m+(u-c)) (update r E c u k p)

abbrev State (I : Type) := I × ℕ × Scores

def move (L : I → I → Prop) (r : ℕ) (a b : State I) :=
  ∃ w, Script L r b.1 b.2.1 b.2.2 a.1 w a.2.2 ∧ a.2.1<w

theorem Script.free (h : Script L r x n D y m E) : ∃ f, Prep r n D m E f := by
  induction h with
  | refl => exact ⟨_,.refl⟩
  | more _ a z k p _ ih =>
    obtain ⟨_,t⟩ := ih
    exact ⟨_,.step t a z (Nat.lt_succ_of_le k) p⟩

theorem proj {a b} (h : move L r a b) : step r a.2 b.2 := by
  obtain ⟨_,t,l⟩ := h
  obtain ⟨_,p⟩ := t.free
  exact ⟨_,_,_,p,l,rfl⟩

theorem preserved (x : I) (h : test r P Q) : move L r (x,P) (x,Q) := by
  suffices t : ∀ {m n D E}, Kept r n D m E → Script L r x n D x m E by
    obtain ⟨_,z,w⟩ := h
    exact ⟨_,t z,w⟩
  intro m n D E u
  induction u with
  | refl => exact .refl
  | @step m E c u k p _ a d f w l ih =>
    refine .more ih a d (Nat.le_of_lt_succ f) w (.inr ⟨rfl,?_⟩)
    rcases l with e|z
    · exact .inl e
    exact .inr (.inr ⟨p,0,z.1,z.2,by decide,rfl⟩)

theorem access {a} (z : Acc (step r) a) (x : I) : Acc (move L r) (x,a) := by
  induction z generalizing x with
  | intro a _ ih =>
    constructor
    intro y q
    exact ih _ (proj q) _

theorem lower_bound {a : State I} (h : Acc (move L r) a) (w : Acc (test r) a.2) :
    w.rank ≤ h.rank := by
  induction h with
  | intro z h ih =>
    rw [Acc.rank_eq w,Ordinal.iSup_le_iff]
    rintro ⟨u,q⟩
    exact Order.succ_le_iff.mpr ((ih _ (preserved z.1 q) (w.inv q)).trans_lt
      ((Acc.intro z h).rank_lt_of_rel (preserved z.1 q)))

noncomputable def rank (L : I → I → Prop) (r n : ℕ) (x : I) : Ordinal.{0} :=
  (access (L:=L) (acc r n) x).rank

theorem take (z : Acc (step 0) P) (h : Acc L x) (l : h.rank < z.rank) :
    ∃ Q, ∃ t : step 0 Q P, h.rank ≤ (z.inv t).rank := by
  by_contra! b
  apply l.not_ge
  rw [Acc.rank_eq z,Ordinal.iSup_le_iff]
  rintro ⟨Q,t⟩
  exact Order.succ_le_iff.mpr (b Q t)

theorem handle (a : Script L r x n D y m E) (h : Acc L x) (z : Acc (step 0) P)
    (l : h.rank≤z.rank) :
    ∃ Q, ∃ d : Acc L y, ∃ q : Acc (step 0) Q,
       Clock.Script r P n D Q m E ∧ d.rank≤q.rank := by
  induction a with
  | refl => exact ⟨_,h,z,.refl,l⟩
  | more _ cu un kr p f ih =>
    obtain ⟨T,b,t,s,e⟩ := ih
    rcases f with g|⟨rfl,a⟩
    · obtain ⟨Q,i,v⟩ := take t (b.inv g) ((b.rank_lt_of_rel g).trans_le e)
      exact ⟨_,b.inv g,t.inv i,.more s cu un kr p (Or.inl i),v⟩
    exact ⟨_,b,t,.more s cu un kr p (Or.inr ⟨rfl,a⟩),e⟩

theorem upper_bound {a : State I} (u : Acc (move L r) a)
    (v : Acc (Clock.move r) (P,a.2)) (h : Acc L a.1) (z : Acc (step 0) P)
    (l : h.rank≤z.rank) : u.rank≤v.rank := by
  induction u generalizing P with
  | intro a s ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨y,p⟩
    obtain ⟨w,b,e⟩ := p
    obtain ⟨Q,k,q,f,t⟩ := handle b h z l
    have j : Clock.move r (Q,y.2) (P,a.2) := ⟨w,f,e⟩
    exact Order.succ_le_iff.mpr
      ((ih y ⟨w,b,e⟩ (v.inv j) k q t).trans_lt (v.rank_lt_of_rel j))

theorem room (h : Acc L x) (e : h.rank<fixed 0 (H+2)) :
    ∃ b, h.rank ≤ (Clock.refuel H b).rank := by
  by_contra! a
  rw [←Clock.level H] at e
  exact e.not_ge (ciSup_le fun b => (a b).le)

theorem unchanged (r H : ℕ) (h : Acc L x) (e : h.rank < fixed 0 (H+2)) :
    rank L r (H+2) x = fixed r (H+2) := by
  obtain ⟨b,f⟩ := room h e
  let u := access (L:=L) (acc r (H+2)) x
  let v := Clock.access (acc r (H+2)) (Clock.seed H b)
  exact le_antisymm ((upper_bound u v h (Clock.refuel H b) f).trans_eq
    (Clock.exact r (Clock.limits H b))) (lower_bound u (accTest (acc r _)))

theorem sameY (r H : ℕ) (h : Acc L x)
    (e : h.rank<roundRank (s:=1) (by decide) (H+2)) :
    rank L r (H+2) x = roundRank (Nat.zero_lt_succ r) (H+2) := by
  rw [←finite 0] at e
  exact (unchanged r H h e).trans (finite _ _)

#print axioms handle
#print axioms sameY
end OneY.PairPTO.Window.Relax.Meter
