import Carry.After
namespace OneY.PairPTO.Window.Relax.Neighbour
open Price (old liftPrice)
variable {r n m c u k i x y a p l q j t w : ℕ} {D E : Scores} {M P : Price}

theorem topvalue (kr : k≤r) (e : k=r → q=p) :
    Prices.cap k p u r=Prices.cap k q (S u) r := by
  unfold Prices.cap
  rw [if_neg (not_lt_of_ge kr),if_neg (not_lt_of_ge kr)]
  split
  · next a => exact (e a.symm).symm
  rfl

theorem Track.top (h : Track r n D E) (cu : c<u) (un : u<n)
    (kr : k≤r) (e : k=r → q=p) (xy : x≤y) (yn : y<n+(u-c)) :
    update r D c u k p r x y ≤ update r E (S c) (S u) k q r (S x) (S y) := by
  rw [Priority.formula le_rfl kr,Priority.formula le_rfl kr,topvalue kr e]
  simp only [row,if_neg (Nat.lt_irrefl r),S_lt]
  by_cases yu : y<u
  · rw [if_pos yu,if_pos yu];exact h.last xy (yu.trans un)
  rw [if_neg yu,if_neg yu,show S y-(S u-S c)=S (y-(u-c)) by unfold S;omega]
  by_cases xc : x<c
  · rw [if_pos xc,if_pos xc];exact h.last (by omega) (by omega)
  rw [if_neg xc,if_neg xc]
  by_cases xu : x<u
  · rw [if_pos xu,if_pos xu]
    exact min_le_min (min_le_min le_rfl (h.last xu.le un)) (h.last (by omega) (by omega))
  rw [if_neg xu,if_neg xu,show S x-(S u-S c)=S (x-(u-c)) by unfold S;omega]
  exact h.last (by omega) (by omega)

theorem Track.next (h : Track r n D E) (cu : c<u) (un : u<n) (kr : k≤r)
    (v : p<D k c u) (pay : q<E k (S c) (S u)) (e : k=r → q=p) (cash : k<r → 2*p≤q) :
    Track r (n+(u-c)) (update r D c u k p) (update r E (S c) (S u) k q) := by
  have sc := S_lt.mpr cu
  have su := S_lt.mpr un
  have big := h.tgt.next sc su kr pay
  rw [S_width n c u cu] at big
  refine ⟨h.src.next cu un kr v,big,?_,fun xy b => h.top cu un kr e xy b⟩
  intro i ir
  rw [update,if_pos ir,Prices.copy,update,if_pos ir,Prices.copy]
  apply Parallel.next
  refine ⟨h.bands ir,h.src.2.1 ir,h.tgt.2.1 ir,cu,un,h.src.limit cu un kr v i,?_,?_⟩
  · unfold Prices.cap S; split_ifs <;> omega
  have := h.src.1 kr cu.le un
  unfold Prices.cap S
  split_ifs <;> omega

theorem Track.trim (h : Track r n D E) (l : m≤n) : Track r m D E := by
  refine ⟨h.src.trim l,h.tgt.trim (S_le.mpr l),?_,fun xy b => h.last xy (b.trans_le l)⟩
  intro i g
  let t := h.bands g
  exact ⟨fun b => t.pin (b.trans_le l),fun a b => t.pos a (b.trans_le l),
    fun a b => t.pair a (b.trans_le l),fun a b k => t.read a b (k.trans_le l)⟩

inductive Extend (r n : ℕ) (D : Scores) : ℕ → Scores → Prop
  | refl : Extend r n D n D
  | more {m : ℕ} {E : Scores} {c u k p : ℕ} :
      Extend r n D m E → c<u → u<m → k≤r → p<E k c u → Near r E k p c →
      Extend r n D (m+(u-c)) (update r E c u k p)

def move (r : ℕ) (a b : ℕ × Scores) :=
  ∃ w, Extend r b.1 b.2 w a.2 ∧ a.1<w

theorem forward {a b} (h : test r a b) : move r a b := by
  suffices t : ∀ {m n D E}, Kept r n D m E → Extend r n D m E by
    obtain ⟨_,z,w⟩ := h
    exact ⟨_,t z,w⟩
  intro m n D E u
  induction u with
  | refl => exact .refl
  | @step m E c u k p _ a b d w l ih =>
    refine .more ih a b (Nat.le_of_lt_succ d) w ?_
    rcases l with e|z
    · exact .inl e
    exact .inr (.inr ⟨p,0,z.1,z.2,by decide,rfl⟩)

theorem backward {F : Scores} (h : Track r n D E) (p : Extend r n D m F) :
    ∃ A, Kept r (S n) E (S m) A ∧ Track r m F A := by
  induction p with
  | refl => exact ⟨_,.refl,h⟩
  | @more m F c u k p _ cu un kr v e ih =>
    obtain ⟨A,t,w⟩ := ih
    obtain ⟨q,a,b,f,d⟩ := w.pay cu un kr v e
    have z := Kept.step t (S_lt.mpr cu) (S_lt.mpr un) (Nat.lt_succ_of_le kr) a b
    rw [S_width _ _ _ cu] at z
    exact ⟨_,z,w.next cu un kr v a f d⟩

theorem lift_move {a b : ℕ × Scores} (h : Track r b.1 b.2 E) (p : move r a b) :
    ∃ F, test r (S a.1,F) (S b.1,E) ∧ Track r a.1 a.2 F := by
  obtain ⟨_,z,t⟩ := p
  obtain ⟨_,q,u⟩ := backward h z
  exact ⟨_,⟨_,q,S_lt.mpr t⟩,u.trim t.le⟩

#print axioms Track.next
#print axioms lift_move
end OneY.PairPTO.Window.Relax.Neighbour
