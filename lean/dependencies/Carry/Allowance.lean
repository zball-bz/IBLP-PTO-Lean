import Carry.Reserve
namespace OneY.PairPTO.Window.Relax.Budget
open Neighbour (Good good Near)
variable {r B b d n m c u k i x y a p l q j t w : ℕ} {D E : Scores} {M P : Price}

theorem Track.top (h : Track B b r n D E) (cu : c<u) (un : u<n)
    (kr : k≤r) (e : k=r → q=p) (xy : x≤y) (yn : y<n+(u-c)) :
    update r D c u k p r x y ≤ update r E (S B c) (S B u) k q r (S B x) (S B y) := by
  have same : Prices.cap k p u r=Prices.cap k q (S B u) r := by
    unfold Prices.cap
    rw [if_neg (not_lt_of_ge kr),if_neg (not_lt_of_ge kr)]
    split
    · next a => exact (e a.symm).symm
    rfl
  rw [Priority.formula le_rfl kr,Priority.formula le_rfl kr,same]
  simp only [row,if_neg (Nat.lt_irrefl r),SL]
  by_cases yu : y<u
  · rw [if_pos yu,if_pos yu];exact h.last xy (yu.trans un)
  rw [if_neg yu,if_neg yu,(translate B cu y (by omega : c≤y)).resolve_right yu]
  by_cases xc : x<c
  · rw [if_pos xc,if_pos xc];exact h.last (by omega) (by omega)
  rw [if_neg xc,if_neg xc]
  by_cases xu : x<u
  · rw [if_pos xu,if_pos xu]
    exact min_le_min (min_le_min le_rfl (h.last xu.le un)) (h.last (by omega) (by omega))
  rw [if_neg xu,if_neg xu,(translate B cu x (by omega : c≤x)).resolve_right xu]
  exact h.last (by omega) (by omega)

theorem Track.next (h : Track B b r n D E) (cu : c<u) (un : u<n) (kr : k≤r)
    (v : p<D k c u) (db : d≤b) (f : Paid B d r c u k p q D E) :
    Track B d r (n+(u-c)) (update r D c u k p) (update r E (S B c) (S B u) k q) := by
  have big := h.tgt.next (SL.mpr cu) (SL.mpr un) kr f.pay
  rw [width B n cu] at big
  refine ⟨db.trans h.bal,h.src.next cu un kr v,big,?_,fun xy t => h.top cu un kr f.pub xy t⟩
  intro i ir
  rw [update,if_pos ir,Prices.copy,update,if_pos ir,Prices.copy]
  exact (h.line cu un kr v db f ir).next

theorem Track.trim (h : Track B b r n D E) (l : m≤n) : Track B b r m D E := by
  refine ⟨h.bal,h.src.trim l,h.tgt.trim (SE.mpr l),?_,fun xy a => h.last xy (a.trans_le l)⟩
  intro i g
  let t := h.bands g
  exact ⟨fun a => t.pin (a.trans_le l),fun a z => t.pos a (z.trans_le l),
    fun a z => t.pair a (z.trans_le l),fun a z v => t.read a z (v.trans_le l)⟩

inductive Script (r b n : ℕ) (D : Scores) : ℕ → ℕ → Scores → Prop
  | refl : Script r b n D b n D
  | more {d m : ℕ} {E : Scores} {c u k p j : ℕ} :
      Script r b n D d m E → c<u → u<m → k≤r → p<E k c u →
      j≤d → (j<d ∨ Near r E k p c) →
      Script r b n D j (m+(u-c)) (update r E c u k p)

abbrev State := ℕ × ℕ × Scores

def move (r : ℕ) (a b : State) :=
  ∃ w, Script r b.1 b.2.1 b.2.2 a.1 w a.2.2 ∧ a.2.1<w

theorem Script.less (h : Script r b n D d m E) : d≤b := by
  induction h with
  | refl => exact le_rfl
  | more _ _ _ _ _ l _ ih => exact l.trans ih

theorem Script.up (h : Script r b n D d m E) (v : Good r n D) : Good r m E := by
  induction h with
  | refl => exact v
  | more _ e l k p _ _ ih => exact ih.next e l k p

theorem Script.free (h : Script r b n D d m E) : ∃ e, Prep r n D m E e := by
  induction h with
  | refl => exact ⟨_,.refl⟩
  | more _ a z k p _ _ ih =>
    obtain ⟨_,t⟩ := ih
    exact ⟨_,.step t a z (Nat.lt_succ_of_le k) p⟩

theorem proj {a b} (h : move r a b) : step r a.2 b.2 := by
  obtain ⟨_,t,l⟩ := h
  obtain ⟨_,p⟩ := t.free
  exact ⟨_,_,_,p,l,rfl⟩

theorem preserved {x y} (b : ℕ) (h : test r x y) : move r (b,x) (b,y) := by
  suffices t : ∀ {m n D E}, Kept r n D m E → Script r b n D b m E by
    obtain ⟨_,z,w⟩ := h
    exact ⟨_,t z,w⟩
  intro m n D E u
  induction u with
  | refl => exact .refl
  | @step m E c u k p _ a d f w l ih =>
    refine .more ih a d (Nat.le_of_lt_succ f) w le_rfl (.inr ?_)
    rcases l with e|z
    · exact .inl e
    exact .inr (.inr ⟨p,0,z.1,z.2,by decide,rfl⟩)

theorem backward {F : Scores} (h : Track B b r n D E) (p : Script r b n D d m F) :
    ∃ A, Kept r (S B n) E (S B m) A ∧ Track B d r m F A := by
  induction p with
  | refl => exact ⟨_,.refl,h⟩
  | @more v m F c u k p j _ cu un kr e l t ih =>
    obtain ⟨A,a,w⟩ := ih
    obtain ⟨q,f⟩ := w.pay cu un kr e l t
    have z := Kept.step a (SL.mpr cu) (SL.mpr un) (Nat.lt_succ_of_le kr) f.pay f.legal
    rw [width B m cu] at z
    exact ⟨_,z,w.next cu un kr e l f⟩

theorem lift_move {a b : State} (h : Track B b.1 r b.2.1 b.2.2 E) (p : move r a b) :
    ∃ F, test r (S B a.2.1,F) (S B b.2.1,E) ∧ Track B a.1 r a.2.1 a.2.2 F := by
  obtain ⟨_,z,t⟩ := p
  obtain ⟨_,q,u⟩ := backward h z
  exact ⟨_,⟨_,q,SL.mpr t⟩,u.trim t.le⟩

#print axioms Track.next
#print axioms lift_move
end OneY.PairPTO.Window.Relax.Budget
