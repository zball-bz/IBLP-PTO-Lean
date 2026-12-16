import Carry.Card

/-! Play preparations of one round of the static clock in all of its
private instances. This does not change the simulated logical table. -/
namespace OneY.PairPTO.Window.Relax.Clock
open Budget (Track S)
variable {r B b d n m c u k i x y z a p l q j t v g : ℕ} {D E F T U : Scores}
  {f : ℕ → ℕ}

structure Box (r n B b : ℕ) (D T E : Scores) : Prop where
  paid : Track B b r n D E
  live : cards r B b n T E

theorem trans (t : Kept r n D m E) (w : Kept r m E l F) : Kept r n D l F := by
  induction w with
  | refl => exact t
  | step _ a b c d g ih => exact .step ih a b c d g

theorem many (h : Box r n B b D T E) (cu : c<u) (ub : u<b)
    (q : p<T 0 c u) (j : ℕ) (l : j≤n+1) :
    ∃ F, Kept r (S B n) E (col B (u-c) j n) F ∧
      Flex (col B (u-c) j) (edge B b (u-c) j) r n D F ∧
      part r B b n (u-c) j T (update 0 T c u 0 p) F := by
  have h0 := h.paid.bal
  have un := ub.trans_le h0
  induction j with
  | zero =>
    rw [startC,start]
    exact ⟨_,.refl,unfoldTrack h.paid,begins h.live _⟩
  | succ j ih =>
    have jn : j≤n := by omega
    obtain ⟨F,a,g,w⟩ := ih (by omega)
    let z := site B (u-c) j j
    have c0 : 0<z+c := by unfold z site;omega
    have e : z+c<z+u := by omega
    have v : z+u<col B (u-c) j n := length _ un jn
    have paid := q.trans_le (at_cut w jn cu.le ub)
    have m := grow g e v c0 paid (clear _ un n c)
    rw [key j cu un,addresser cu ub (by omega)] at m
    have k := Kept.step (p:=p) a e v (Nat.lt_succ_self _) paid (.inl rfl)
    have eq := congrFun (key j cu un) n
    rw [Function.comp_apply,Price.old_of_ge (e.trans v).le] at eq
    rw [eq] at k
    exact ⟨_,k,m,changes w jn cu ub h0⟩

theorem advance (h : Box r n B b D T E) (cu : c<u) (ub : u<b)
    (q : p<T 0 c u) :
    ∃ F, Kept r (S B n) E (S (B+(u-c)) n) F ∧
      Box r n (B+(u-c)) (b+(u-c)) D (update 0 T c u 0 p) F := by
  obtain ⟨F,v,g,w⟩ := many h cu ub q _ le_rfl
  rw [endC B _ (Nat.lt_succ_self n)] at v
  refine ⟨_,v,close g (Nat.add_le_add_right h.paid.bal _) ?_ ?_,finishes w⟩
  · intro x l;exact endC _ _ (by omega)
  intro x l;exact endAt _ _ _ (by omega)

theorem advanceAll (h : Box r n B b D T E) (s : Prep 0 b T m U f) :
    ∃ b' F, Kept r (S B n) E (S b' n) F ∧ Box r n b' m D U F := by
  induction s with
  | refl => exact ⟨_,_,.refl,h⟩
  | @step m T f c u k p _ cu ub hk q ih =>
    obtain rfl : k=0 := by omega
    obtain ⟨b',F,w,j⟩ := ih
    obtain ⟨G,y,t⟩ := advance j cu ub q
    exact ⟨_,_,trans w y,t⟩

#print axioms many
#print axioms advanceAll
end OneY.PairPTO.Window.Relax.Clock
