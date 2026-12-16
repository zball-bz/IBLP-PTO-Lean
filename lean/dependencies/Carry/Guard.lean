import Carry.Recover

/-!
One intrinsic condition on the *paying row* of a lower band.
No hidden choice of row lists occurs in the definition of this game.
-/
namespace OneY.PairPTO.Window.Relax
open Ordinal Stamp
variable {r n m c u k j i x y t p : ℕ} {D E F G : Scores} {M : Prices}

def Legal (r : ℕ) (E : Scores) (k p c : ℕ) := k=r ∨ (p≤c ∧ E k p c=p+1)

inductive Kept (r n : ℕ) (D : Scores) : ℕ → Scores → Prop
  | refl : Kept r n D n D
  | step {m : ℕ} {E : Scores} {c u k p : ℕ} :
    Kept r n D m E → c<u → u<m → k<r+1 → p+1≤E k c u → Legal r E k p c →
    Kept r n D (m+(u-c)) (update r E c u k p)

def test (r : ℕ) (x y : ℕ × Scores) :=
  ∃ m, Kept r y.1 y.2 m x.2 ∧ x.1<m

theorem Kept.unrestricted (b : Kept r n D m E) : ∃ f, Prep r n D m E f := by
  induction b with
  | refl => exact ⟨_,.refl⟩
  | step _ a c h p _ ih =>
    obtain ⟨_,k⟩ := ih
    exact ⟨_,.step k a c h p⟩

theorem sub {a b : ℕ × Scores} (h : test r a b) : step r a b := by
  obtain ⟨m,t,l⟩ := h
  obtain ⟨_,p⟩ := t.unrestricted
  exact ⟨_,_,_,p,l,rfl⟩

structure Match (r n : ℕ) (D E : Scores) (M : Prices) : Prop where
  valid : D.Valid (r+1) n
  top : D r=E r
  part : ∀ {i}, i<r → Price.Valid (E i) n ∧ Tight r n i (D i) (E i) (M i)

theorem firstMatch (r n : ℕ) :
    Match r n Scores.initial Scores.initial (fun _ _ t => t) := by
  refine ⟨Scores.initial_valid _ _,rfl,?_⟩
  intro i hi
  refine ⟨(Prices.full_valid r n).layer hi,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp only [Scores.initial,Visible,Nat.zero_add] <;> intros <;> first | trivial | omega

theorem top_copy (_hk : k≤r) (eq : k=r → j=p) :
    Score.copy (D r) c u k j r=Score.copy (D r) c u k p r := by
  funext x y
  have same : Score.cap (D r) u k j r=Score.cap (D r) u k p r := by
    unfold Score.cap;split_ifs <;> first | rfl | exact eq (by omega)
  simp only [Score.copy,Score.seam,same]

theorem Match.both (h : Match r n D E M) (cu : c<u) (un : u<n) (hk : k<r+1)
    (pay : j+1≤D k c u) (eq : k=r → j=p) (tag : k<r → M k c j=p) :
    ∃ T, Match r (n+(u-c)) (Scores.copy D c u k j) (update r E c u k p) T := by
  refine ⟨fun i => put (D i) 0 c u k i (M i),h.valid.copy cu un hk pay,?_,?_⟩
  · rw [update,if_neg (Nat.lt_irrefl _),Scores.copy,Scores.copy,←h.top]
    exact top_copy (by omega) eq
  intro i hi
  have pair := h.part hi
  rw [update,if_pos hi]
  exact pair.2.next hi (h.valid.layer (by omega)) pair.1 (by omega) cu un
      (h.valid.allowed cu un hk pay i) (by rintro rfl;exact tag hi)

theorem Match.forward (h : Match r n D E M) (cu : c<u) (un : u<n) (hk : k<r+1)
    (pay : j+1≤D k c u) :
    ∃ p T, p+1≤E k c u ∧ Legal r E k p c ∧
      Match r (n+(u-c)) (Scores.copy D c u k j) (update r E c u k p) T := by
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with q|q
  · obtain ⟨T,t⟩ := h.both cu un hk pay (p:=j) (fun _ => rfl) (by omega)
    exact ⟨j,T,by rw [q,←h.top,←q];exact pay,.inl q,t⟩
  have w := (h.part q).2
  have small := Nat.lt_of_lt_of_le (show j<D k c u from pay) ((h.valid.layer hk).bound cu un)
  have l := w.pays cu.le un pay
  simp only [Visible,Nat.zero_add] at l
  obtain ⟨T,t⟩ := h.both cu un hk pay (p:=M k c j) (by omega) (fun _ => rfl)
  exact ⟨_,T,l,.inr ⟨by simpa using w.room (cu.trans un) small,w.parent (cu.trans un) small⟩,t⟩

theorem Match.backward (h : Match r n D E M) (cu : c<u) (un : u<n) (hk : k<r+1)
    (pay : p+1≤E k c u) (ok : Legal r E k p c) :
    ∃ j T, j+1≤D k c u ∧
      Match r (n+(u-c)) (Scores.copy D c u k j) (update r E c u k p) T := by
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with q|q
  · have a : p+1≤D k c u := by rw [q,h.top,←q];exact pay
    obtain ⟨T,t⟩ := h.both cu un hk a (p:=p) (fun _ => rfl) (by omega)
    exact ⟨p,T,a,t⟩
  have w := (h.part q).2
  have f := ok.resolve_left q.ne
  obtain ⟨j,jh,jp⟩ := w.readAt q (h.valid.layer hk) f.1 (cu.trans un) f.2
  have a : j+1≤D k c u := w.exactRow cu.le un jh (by rw [jp];exact pay)
  obtain ⟨T,t⟩ := h.both cu un hk a (p:=p) (by omega) (fun _ => jp)
  exact ⟨j,T,a,t⟩

theorem Match.trim (h : Match r n D E M) (l : m≤n) : Match r m D E M := by
  refine ⟨h.valid.trim l,h.top,?_⟩
  intro i hi
  obtain ⟨v,b⟩ := h.part hi
  exact ⟨⟨fun e => v.diag (e.trans_le l),fun f e => v.bound f (e.trans_le l),
    fun a b e => v.same a b (e.trans_le l)⟩,
    ⟨fun h => b.room (h.trans_le l),fun h => b.up (h.trans_le l),
    fun k {_ _} h => b.diag k (h.trans_le l),fun k {_ _} h => b.pub k (h.trans_le l),
    fun a h => b.same a (h.trans_le l),fun a h => b.pays a (h.trans_le l)⟩,
    fun a h => b.exactRow a (h.trans_le l),fun h => b.parent (h.trans_le l)⟩

#print axioms Match.forward
#print axioms Match.backward
end OneY.PairPTO.Window.Relax
