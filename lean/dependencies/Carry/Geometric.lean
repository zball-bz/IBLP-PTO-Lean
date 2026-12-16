import Carry.Seam

/-! Every genuine score payment has a payment on a finite window of the
same number of levels, with only H fixed public roots. -/
namespace OneY.PairPTO.Window.Stamp
open Price (old old_of_ge)
variable {r H n c u k j i x y t l p b : ℕ} {D : Score} {M : Price} {B : ℕ → ℕ → ℕ}

theorem side (a : c<u) (xu : x<n+(u-c)) : x<u ∨ ∃ z, z<n ∧ x=old c u z := by
  by_cases h : x<u
  · exact .inl h
  refine .inr ⟨x-(u-c),by omega,?_⟩
  rw [old_of_ge (by omega : c≤x-(u-c))];omega

theorem Chart.copy (C : Chart r H n i D M B) (v : Score.Valid D n)
    (w : Price.Valid M (H+n)) (hk : k≤r) (a : c<u) (hu : u<n)
    (ok : Score.Allowed D c u k j i) (pay : i=k → B c j=p) :
    Chart r H (n+(u-c)) i (Score.copy D c u k j i)
      (Price.copy M (H+c) (H+u) (Prices.cap k p (H+u) i)) (put D H c u k i B) := by
  constructor
  · intro x t hx ht
    rcases side a hx with l|⟨z,h,rfl⟩
    · rw [Score.copy_internal l] at ht
      rw [put,if_pos l]
      exact C.room (l.trans hu) ht
    rw [Score.copy_old a le_rfl] at ht
    rw [C.put_at_old a hu ht]
    exact C.house v a hu h ht
  · intro x l t hx lt ht
    rcases side a hx with h|⟨z,h,rfl⟩
    · rw [Score.copy_internal h] at ht
      rw [put,put,if_pos h,if_pos h]
      exact C.up (h.trans hu) lt ht
    rw [Score.copy_old a le_rfl] at ht
    rw [C.put_at_old a hu (lt.trans ht),C.put_at_old a hu ht]
    exact C.rise v hk a hu ok h lt ht
  · intro ir x t hx ht
    rcases side a hx with h|⟨z,h,rfl⟩
    · rw [Score.copy_internal h] at ht
      rw [put,if_pos h]
      exact C.diag ir (h.trans hu) ht
    rw [Score.copy_old a le_rfl] at ht
    rw [C.put_at_old a hu (show t < Score.updated D c u k i z z by omega)]
    exact C.endRow v a hu ok ir h ht
  · intro ir x t hx ht
    rcases side a hx with h|⟨z,h,rfl⟩
    · rw [Score.copy_internal h] at ht
      rw [put,if_pos h]
      exact C.pub ir (h.trans hu) ht
    rw [Score.copy_old a le_rfl] at ht
    rw [C.put_at_old a hu ht]
    exact C.fixed hk ir h ht
  · exact fun a' h l => (C.copy_edge v w hk a hu ok pay a' h l).1
  exact fun a' h l => (C.copy_edge v w hk a hu ok pay a' h l).2

structure Book (r H n : ℕ) (S : Scores) (P : Prices) (T : Prices) : Prop where
  ok : S.Valid (r+1) n
  valid : P.Valid (r+1) (H+n)
  layer : ∀ {i}, i<r+1 → Chart r H n i (S i) (P i) (T i)

def original (r H : ℕ) : Prices := fun i _ t => if i<r then H+t else t

theorem initial (r : ℕ) (l : n≤H) : Book r H n Scores.initial Prices.full (original r H) := by
  refine ⟨Scores.initial_valid _ _, Prices.full_valid _ _,?_⟩
  intro i k
  constructor <;> simp only [Scores.initial,Prices.full,original,Visible] <;>
    intros <;> (first | trivial | split_ifs <;> omega)

variable {S : Scores} {P T : Prices}

theorem Book.fire (d : Book r H n S P T) (a : c<u) (hu : u<n) (hk : k<r+1)
    (e : j+1≤S k c u) :
    let p := T k c j
    Admits r H k p ∧ p+1≤P k (H+c) (H+u) ∧
    Book r H (n+(u-c)) (Scores.copy S c u k j) (Prices.copy P (H+c) (H+u) k p)
      (fun i => put (S i) H c u k i (T i)) := by
  have g := d.layer hk
  have paid := g.pays a.le hu e
  have pre : j < S k c c := lt_of_lt_of_le e ((d.ok.layer hk).bound a hu)
  have hp : Admits r H k (T k c j) :=
    ⟨hk,(Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).imp_right (fun l =>
      g.pub l (a.trans hu) pre)⟩
  have v := d.valid.copy (θ:=T k c j) (by omega : H+c<H+u) (by omega : H+u<H+n) hk paid
  rw [show H+n+(H+u-(H+c))=H+(n+(u-c)) by omega] at v
  exact ⟨hp,paid, d.ok.copy a hu hk e,v,fun {i} hi =>
    (d.layer hi).copy (d.ok.layer hi) (d.valid.layer hi) (by omega) a hu
      (d.ok.allowed a hu hk e _) (by rintro rfl; rfl)⟩

theorem Book.trim (d : Book r H n S P T) {m} (l : m≤n) : Book r H m S P T := by
  refine ⟨d.ok.trim l,?_,?_⟩
  · have z : H+m ≤ H+n := by omega
    exact ⟨fun {i} hi =>
      ⟨fun e => (d.valid.layer hi).diag (e.trans_le z),
       fun g e => (d.valid.layer hi).bound g (e.trans_le z),
       fun g h e => (d.valid.layer hi).same g h (e.trans_le z)⟩,
      fun a h m b => d.valid.lower a h m (b.trans_le z)⟩
  intro i hi
  have c := d.layer hi
  exact ⟨fun h => c.room (h.trans_le l),fun h => c.up (h.trans_le l),
    fun k {_ _} h => c.diag k (h.trans_le l),fun k {_ _} h => c.pub k (h.trans_le l),
    fun a h => c.same a (h.trans_le l),fun a h => c.pays a (h.trans_le l)⟩

#print axioms Book.fire
end OneY.PairPTO.Window.Stamp
