import Carry.Sync

/-! A clock step is a genuine one-band round, with all the usual
unbounded finite preparations and a *subsequent* strict suffix cut. -/
namespace OneY.PairPTO.Window.Relax.Clock
open Budget (S)
open Price (old)
open Neighbour (Near)
variable {r B b d n m c u k i x y z a p l q j t g : ℕ} {D E F T U : Scores}
  {P Q : ℕ × Scores}

theorem address (B c u g t : ℕ) (cg : c<g) (cu : c<u) :
    old (S B c) (S B u) (base B g + t) = base B (g+(u-c)) + t := by
  have e := Nat.mul_le_mul_left (B+2) (show c+1≤g from cg)
  rw [Nat.mul_succ] at e
  rw [Price.old_of_ge (by unfold S base;omega),base,base,Nat.mul_add]
  unfold S
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left (B+2) cu.le
  omega

theorem during (h : cards r B b n T E) (v : b≤B) (db : d≤b)
    (cu : c<u) (un : u<n) (kr : k≤r) (p : ℕ) :
    cards r B d (n+(u-c)) T (update r E (S B c) (S B u) k p) := by
  intro g gn x y xy yd
  by_cases u0 : g≤u
  · have l := Nat.mul_le_mul_left (B+2) u0
    rw [keep (Budget.SL.mpr cu) (by unfold S base;omega)]
    exact h (u0.trans un.le) xy (yd.trans_le db)
  let a := g-(u-c)
  have ag : g=a+(u-c) := by unfold a;omega
  have ca : c<a := by unfold a;omega
  have an : a≤n := by unfold a;omega
  rw [ag,←address B c u a x ca cu,←address B c u a y ca cu,
    oldTop (Budget.SL.mpr cu) kr (Nat.add_le_add_left xy _)]
  exact h an xy (yd.trans_le db)

theorem single (h : Box r n B b D T E) (cu : c<u) (un : u<n) (kr : k≤r)
    (v : p<D k c u) (db : d≤b) (f : d<b ∨ Near r D k p c) :
    ∃ F, Kept r (S B n) E (S B (n+(u-c))) F ∧
         Box r (n+(u-c)) B d (update r D c u k p) T F := by
  obtain ⟨q,cost⟩ := h.paid.pay cu un kr v db f
  have t := Kept.step Kept.refl (Budget.SL.mpr cu) (Budget.SL.mpr un)
    (Nat.lt_succ_of_le kr) cost.pay cost.legal
  rw [Budget.width B n cu] at t
  exact ⟨_,t,h.paid.next cu un kr v db cost,
    during h.live h.paid.bal db cu un kr q⟩

theorem timed (h : Box r n B P.1 D P.2 E) (cu : c<u) (un : u<n) (kr : k≤r)
    (v : p<D k c u) (f : step 0 Q P ∨ (Q=P ∧ Near r D k p c)) :
    ∃ b' F, Kept r (S B n) E (S b' (n+(u-c))) F ∧
         Box r (n+(u-c)) b' Q.1 (update r D c u k p) Q.2 F := by
  rcases f with g|⟨rfl,a⟩
  · obtain ⟨l,W,e,j,d,s⟩ := g
    subst W
    obtain ⟨b',F,z,w⟩ := advanceAll h j
    obtain ⟨G,k,q⟩ := single w cu un kr v d.le (Or.inl d)
    exact ⟨_,_,trans z k,q⟩
  obtain ⟨F,t,z⟩ := single h cu un kr v le_rfl (Or.inr a)
  exact ⟨_,_,t,z⟩

inductive Script (r : ℕ) (b : ℕ × Scores) (n : ℕ) (D : Scores) :
    (ℕ × Scores) → ℕ → Scores → Prop
  | refl : Script r b n D b n D
  | more {d j : ℕ × Scores} {m : ℕ} {E : Scores} {c u k p : ℕ} :
      Script r b n D d m E → c<u → u<m → k≤r → p<E k c u →
      (step 0 j d ∨ j=d ∧ Near r E k p c) →
      Script r b n D j (m+(u-c)) (update r E c u k p)

abbrev State := (ℕ × Scores) × ℕ × Scores

def move (r : ℕ) (a b : State) :=
  ∃ w, Script r b.1 b.2.1 b.2.2 a.1 w a.2.2 ∧ a.2.1<w

theorem backward (h : Box r n B P.1 D P.2 E) (t : Script r P n D Q m F) :
    ∃ b' G, Kept r (S B n) E (S b' m) G ∧ Box r m b' Q.1 F Q.2 G := by
  induction t with
  | refl => exact ⟨_,_,.refl,h⟩
  | more _ cu un kr v f ih =>
    obtain ⟨b',A,t,w⟩ := ih
    obtain ⟨a',Z,u,q⟩ := timed w cu un kr v f
    exact ⟨_,_,trans t u,q⟩

theorem trim (h : Box r n B b D T E) (l : m≤n) : Box r m B b D T E :=
  ⟨h.paid.trim l,fun _ x => h.live (x.trans l)⟩

theorem lift_move {a b : State} (h : Box r b.2.1 B b.1.1 b.2.2 b.1.2 E)
    (p : move r a b) :
    ∃ b' F, test r (S b' a.2.1,F) (S B b.2.1,E) ∧ Box r a.2.1 b' a.1.1 a.2.2 a.1.2 F := by
  obtain ⟨_,z,t⟩ := p
  obtain ⟨_,_,q,u⟩ := backward h z
  exact ⟨_,_,⟨_,q,Budget.SL.mpr t⟩,trim u t.le⟩

#print axioms timed
#print axioms lift_move
end OneY.PairPTO.Window.Relax.Clock
