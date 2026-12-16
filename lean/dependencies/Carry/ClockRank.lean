import Carry.ClockStep

/-!
The ordinal of the private clock can be any proper predecessor of
the *one-band* round rank at this very same initial width.
-/
namespace OneY.PairPTO.Window.Relax.Clock
open Ordinal
open Budget (S)
open Neighbour (good)
variable {r n m H B b d : ℕ} {D E F : Scores} {P Q : ℕ × Scores} {e : ℕ → ℕ}

def Limits (H : ℕ) (P : ℕ × Scores) :=
    (∀ ⦃x y⦄, x<y → y<P.1 → P.2 0 x y≤H) ∧
    (∀ x, x<P.1 → P.2 0 x x≤H+1) ∧ Priority.Small 0 P.1 P.2

def seed (H b : ℕ) := (b,Cap.seed 0 H)

theorem limits (H b : ℕ) : Limits H (seed H b) := by
  constructor
  · intro x y xy _;simp [seed,Cap.seed,xy.ne]
  exact ⟨fun x _ => by simp [seed,Cap.seed],Cap.seed_small ..⟩

theorem Limits.copy (h : Limits H (n,D)) (s : Prep 0 n D m E e) :
    Limits H (m,E) := by
  induction s with
  | refl => exact h
  | @step m G f c u k p _ a b e d ih =>
    have t := top_bound (r:=0) (n:=m) (D:=G) (H:=H) (fun x y => ih.1 x y) ih.2.1 a b e d
    exact ⟨fun _ _ l h => t.1 l h,t.2,ih.2.2.next a b (Nat.le_of_lt_succ e)⟩

theorem Limits.play (h : Limits H P) (q : step 0 Q P) : Limits H Q := by
  obtain ⟨_,D,e,s,l,z⟩ := q
  subst D
  have w := h.copy s
  exact ⟨fun _ _ g v => w.1 g (v.trans l),fun x t => w.2.1 x (t.trans l),fun _ _ _ i x t => w.2.2 i x (t.trans l)⟩

theorem Script.up (s : Script r P n D Q m E)
    (v : Neighbour.Good r n D) (l : Limits H P) : Neighbour.Good r m E ∧ Limits H Q := by
  induction s with
  | refl => exact ⟨v,l⟩
  | more _ a b c d z ih =>
    refine ⟨ih.1.next a b c d,?_⟩
    rcases z with q|⟨rfl,_⟩
    · exact ih.2.play q
    exact ih.2

theorem Script.free (h : Script r P n D Q m E) : ∃ f, Prep r n D m E f := by
  induction h with
  | refl => exact ⟨_,.refl⟩
  | more _ a z k p _ ih =>
    obtain ⟨_,t⟩ := ih
    exact ⟨_,.step t a z (Nat.lt_succ_of_le k) p⟩

theorem proj {a b} (h : move r a b) : step r a.2 b.2 := by
  obtain ⟨_,t,l⟩ := h
  obtain ⟨_,p⟩ := t.free
  exact ⟨_,_,_,p,l,rfl⟩

theorem preserved {x y} (b : ℕ × Scores) (h : test r x y) : move r (b,x) (b,y) := by
  suffices t : ∀ {m n D E}, Kept r n D m E → Script r b n D b m E by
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

theorem access {a} (z : Acc (step r) a) (b : ℕ × Scores) : Acc (move r) (b,a) := by
  induction z generalizing b with
  | intro x _ ih =>
    constructor
    intro y q
    exact ih _ (proj q) _

theorem lower_bound {x : State} (a : Acc (move r) x) (w : Acc (test r) x.2) :
    w.rank ≤ a.rank := by
  induction a with
  | intro y h ih =>
    rw [Acc.rank_eq w,Ordinal.iSup_le_iff]
    rintro ⟨z,q⟩
    exact Order.succ_le_iff.mpr ((ih _ (preserved y.1 q) (w.inv q)).trans_lt
      ((Acc.intro y h).rank_lt_of_rel (preserved y.1 q)))

theorem upper_bound {a : State} (p : Acc (move r) a)
    (s : Acc (test r) (S B a.2.1,E)) (h : Box r a.2.1 B a.1.1 a.2.2 a.1.2 E) :
    p.rank≤s.rank := by
  induction p generalizing E B with
  | intro x _ ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨y,q⟩
    obtain ⟨_,_,k,a⟩ := lift_move h q
    exact Order.succ_le_iff.mpr ((ih y q (s.inv k) a).trans_lt (s.rank_lt_of_rel k))

noncomputable def rank (r n : ℕ) (P : ℕ × Scores) : Ordinal.{0} := (access (acc r n) P).rank

theorem max_clock {x} (v : Limits H P) (a : move r x (P,OneY.PairPTO.start (H+2))) :
    Box r x.2.1 x.1.1 x.1.1 x.2.2 x.1.2 (Cap.seed r H) := by
  let b := x.1.1
  have h := proj a
  rw [←Priority.all_free] at h
  obtain ⟨s,m⟩ := Cap.after h
  obtain ⟨_,t,l⟩ := a
  obtain ⟨g,f⟩ := t.up (good ..) v
  refine ⟨⟨le_rfl,g.trim (Nat.le_of_lt l),Neighbour.cap_good ..,?_,?_⟩,?_⟩
  · intro i hi
    exact Budget.full le_rfl (fun _ _ p q => s hi.le p q)
      (fun _ _ => by simp [Cap.seed,hi])
  · intro u z uz zn
    have w := m le_rfl uz zn
    simp only [Cap.seed,if_neg (Nat.lt_irrefl r)] at w ⊢
    have same : S b u=S b z ↔ u=z := (Budget.mono b).injective.eq_iff
    have bound : u≤S b u := (Budget.mono b).id_le u
    rw [if_congr same rfl rfl];unfold b at *;omega
  intro j _ i k ik kn
  simp only [Cap.seed,if_neg (Nat.lt_irrefl r),Nat.add_right_inj]
  have w := f.2.2 le_rfl ik kn
  rcases ik.eq_or_lt with e|e
  · subst k;have := f.2.1 i kn;split <;> omega
  have := f.1 e kn;split <;> omega

#print axioms max_clock
end OneY.PairPTO.Window.Relax.Clock

namespace OneY.PairPTO.Window.Relax.Clock
open Ordinal
variable {r n H : ℕ} {P : ℕ × Scores}

theorem exact (r : ℕ) (h : Limits H P) : rank r (H+2) P=fixed r (H+2) := by
  refine le_antisymm ?_ (lower_bound (access (acc r (H+2)) P) (accTest (acc r (H+2))))
  unfold rank
  rw [Acc.rank_eq,Ordinal.iSup_le_iff]
  rintro ⟨x,a⟩
  have s := max_clock h a
  have b := Cap.frame true r H (Budget.S x.1.1 x.2.1)
  have c : Acc (test r) (Budget.S x.1.1 x.2.1, Cap.seed r H) := by
    rw [←Priority.all_test];exact b
  have small : c.rank < fixed r (H+2) :=
    (Priority.shiftRank (Priority.all_test r).symm c b).trans_lt
      ((Cap.less true _ _ _).trans_eq (Priority.original r _))
  exact Order.succ_le_iff.mpr
    ((upper_bound ((access (acc r (H+2)) P).inv a) c s).trans_lt small)

theorem normal (r H n : ℕ) : rank r (H+2) (seed H n)=roundRank (Nat.zero_lt_succ r) (H+2) :=
  (exact r (limits H n)).trans (finite _ _)

theorem refuel (H n : ℕ) : Acc (step 0) (seed H n) := by
  rw [←Priority.all_free];exact Cap.frame false 0 H n

theorem fuel_rank (H n : ℕ) : (refuel H n).rank=Cap.rank false 0 H n :=
  Priority.shiftRank (Priority.all_free 0).symm _ _

theorem level (H : ℕ) : (⨆ n, (refuel H n).rank) = fixed 0 (H+2) := by
  have eq (x y) : test 0 x y ↔ step 0 x y := by
    refine ⟨sub,?_⟩
    suffices u : ∀ {n D m E f}, Prep 0 n D m E f → Kept 0 n D m E by
      rintro ⟨_,A,_,p,l,e⟩
      subst A;exact ⟨_,u p,l⟩
    intro n D m E f p
    induction p with
    | refl => exact .refl
    | step _ a b e g ih => exact .step ih a b e g (Or.inl (by omega))
  simp_rw [fuel_rank]
  rw [←Cap.free_lub]
  exact Priority.shiftRank (show step 0=test 0 by ext x y;exact (eq x y).symm)
    (acc _ _) (accTest (acc _ _))

#print axioms exact
#print axioms normal
#print axioms level
end OneY.PairPTO.Window.Relax.Clock
