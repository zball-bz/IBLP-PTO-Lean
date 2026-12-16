import Carry.Priority

/-!
For a fixed cut and upper endpoint keep only the lexicographically
greatest available pair (band, price). All ordinal ranks are unchanged,
for both versions of the game. -/
namespace OneY.PairPTO.Window.Relax.Priority
open Ordinal
variable {r n m c u k j i x y t p q l : ℕ} {D E F G : Scores} {g b : Bool}

inductive Script (g b : Bool) (r n : ℕ) (D : Scores) : ℕ → Scores → Prop
 | refl : Script g b r n D n D
 | more {m : ℕ} {E : Scores} {c u k p : ℕ} :
    Script g b r n D m E → c<u → u<m → Ok g r E c u k p →
    (b=true → Max g r E c u k p) →
    Script g b r n D (m+(u-c)) (update r E c u k p)

def plays (g b : Bool) (r : ℕ) (x y : ℕ × Scores) :=
  ∃ l, Script g b r y.1 y.2 l x.2 ∧ x.1<l

theorem loose : Script false false r n D m E ↔ ∃ e, Prep r n D m E e := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨_,.refl⟩
    | more _ cu un a _ ih =>
      obtain ⟨_,t⟩ := ih
      exact ⟨_,.step t cu un (Nat.lt_succ_of_le a.1) a.2.1⟩
  rintro ⟨_,h⟩
  induction h with
  | refl => exact .refl
  | step _ cu un hk p ih =>
    exact .more ih cu un ⟨Nat.le_of_lt_succ hk,p,by simp⟩ (by simp)

theorem tight : Script true false r n D m E ↔ Kept r n D m E := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | more _ cu un a _ ih =>
      exact .step ih cu un (Nat.lt_succ_of_le a.1) a.2.1 (a.2.2 rfl)
  intro h
  induction h with
  | refl => exact .refl
  | step _ cu un hk p ok ih =>
    exact .more ih cu un ⟨Nat.le_of_lt_succ hk,p,fun _ => ok⟩ (by simp)

theorem all_free (r : ℕ) : plays false false r=step r := by
  funext x y;apply propext
  constructor
  · rintro ⟨_,h,t⟩
    obtain ⟨_,a⟩ := loose.mp h
    exact ⟨_,_,_,a,t,rfl⟩
  rintro ⟨n,F,e,h,t,j⟩
  subst F
  exact ⟨_,loose.mpr ⟨_,h⟩,t⟩

theorem all_test (r : ℕ) : plays true false r=test r := by
  funext x y;apply propext
  simp only [plays,tight,test]

theorem subplay {x y} (h : plays g true r x y) : plays g false r x y := by
  suffices l : ∀ {n m D E}, Script g true r n D m E → Script g false r n D m E by
    obtain ⟨_,t,w⟩ := h
    exact ⟨_,l t,w⟩
  intro n m D E u
  induction u with
  | refl => exact .refl
  | more _ cu un a _ ih => exact .more ih cu un a (by simp)

theorem choose (h : Script g false r n D m F) (a : Small r n D)
    (z : Small r n E) (v : Below r n D E) :
    ∃ G, Script g true r n E m G ∧ Small r m F ∧ Small r m G ∧ Below r m F G := by
  induction h with
  | refl => exact ⟨_,.refl,a,z,v⟩
  | @more m S c u k p _ cu un o _ ih =>
    obtain ⟨G,t,w,f,e⟩ := ih
    obtain ⟨l,q,mx⟩ := (o.lift e f cu un).high
    have bound := o.2.1.trans (w o.1 cu.le un)
    exact ⟨_,.more t cu un mx.1 (fun _ => mx),w.next cu un o.1,
      f.next cu un mx.1.1,e.next cu un o.1 mx.1.1 (mx.2 k p (o.lift e f cu un)) (by omega)⟩

theorem back {x y} (h : plays g false r x y)
    (a : Small r y.1 y.2) (z : Small r y.1 E) (v : Below r y.1 y.2 E) :
    ∃ G, plays g true r (x.1,G) (y.1,E) ∧ Small r x.1 x.2 ∧
      Small r x.1 G ∧ Below r x.1 x.2 G := by
  obtain ⟨_,t,l⟩ := h
  obtain ⟨G,b,d,e,f⟩ := choose t a z v
  exact ⟨G,⟨_,b,l⟩,fun _ _ _ i xy m => d i xy (m.trans l),fun _ _ _ i xy m => e i xy (m.trans l),
    fun _ _ _ i xy m => f i xy (m.trans l)⟩

theorem safe {x} (a : Acc (plays g false r) x) : Acc (plays g true r) x := by
  induction a with
  | intro x _ ih => exact Acc.intro _ fun y h => ih y (subplay h)

theorem first {x} (a : Acc (plays g false r) x) (z : Acc (plays g true r) x) :
    z.rank ≤ a.rank := by
  induction a with
  | intro y h ih =>
    rw [Acc.rank_eq z,Ordinal.iSup_le_iff]
    rintro ⟨t,s⟩
    exact Order.succ_le_iff.mpr ((ih t (subplay s) (z.inv s)).trans_lt
      ((Acc.intro y h).rank_lt_of_rel (subplay s)))

theorem second {x} (a : Acc (plays g false r) x) (b : Acc (plays g true r) (x.1,E))
    (t : Small r x.1 x.2) (z : Small r x.1 E) (v : Below r x.1 x.2 E) :
    a.rank ≤ b.rank := by
  induction a generalizing E with
  | intro y h ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨w,s⟩
    obtain ⟨_,q,d,e,f⟩ := back s t z v
    exact Order.succ_le_iff.mpr ((ih w s (b.inv q) d e f).trans_lt (b.rank_lt_of_rel q))

theorem reachable (g : Bool) (r n : ℕ) : Acc (plays g false r) (start n) := by
  cases g
  · rw [all_free];exact acc _ _
  rw [all_test];exact accTest (acc _ _)

noncomputable def best (g : Bool) (r n : ℕ) : Ordinal.{0} :=
  (safe (reachable g r n)).rank

theorem both (g : Bool) (r n : ℕ) : best g r n=(reachable g r n).rank := by
  have w : Small r (start n).1 (start n).2 := fun _ _ _ _ _ _ => le_rfl
  exact le_antisymm (first _ _) (second _ _ w w (fun _ _ _ _ _ _ => le_rfl))

theorem shiftRank {x : ℕ × Scores} {A B : ℕ × Scores → ℕ × Scores → Prop}
    (a : A=B) (h : Acc A x) (j : Acc B x) : h.rank=j.rank := by
  subst B; rfl

theorem free (r n : ℕ) : best false r n=cost r n :=
  (both false r n).trans (shiftRank (all_free r) _ (acc r n))

theorem original (r n : ℕ) : best true r n=fixed r n :=
  (both true r n).trans (shiftRank (all_test r) _ (accTest (acc r n)))

theorem reduced (r : ℕ) : ceiling r = seedRank (r+2) ↔
    ∀ n, ∃ N, best false r n ≤ best true r N := by
  simp_rw [free,original]
  exact only_guard r

#print axioms choose
#print axioms free
#print axioms original
#print axioms reduced
end OneY.PairPTO.Window.Relax.Priority
