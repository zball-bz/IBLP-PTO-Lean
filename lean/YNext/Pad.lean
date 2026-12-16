import YNext.Triangle

/-! Compress three lexicographic coordinates by ranks of ordinal
triangles. The second coordinate is at most the first, so the
triangles through successive endpoints are true initial segments. -/
namespace YNext.Inside.Clock
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical (Axis)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}

abbrev Ord (B : Case n) := Axis B.H
abbrev brim (B : Case n) := Canonical.a B.H


def pad (B : Case n) : ℕ→Stage B→Stage B
  | 0,x => x
  | n+1,x => HeadClock.next B.H (pad B n x)

def small (B : Case n) (i : ℕ) : Stage B := pad B i (HeadClock.zero B.H)

theorem pad_strict (B : Case n) (k : ℕ) : StrictMono (pad B k) := by
  induction k with
  | zero => exact strictMono_id
  | succ k ih =>
    intro x y l
    rw [pad,pad]
    have a := ih l
    by_contra! e
    have u := (HeadClock.lt_next B.H _).trans_le e
    exact a.not_ge ((HeadClock.lt_next_iff B.H _ _).mp u)

theorem pad_above (B : Case n) (k : ℕ) (x : Stage B) : x≤pad B k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (HeadClock.lt_next B.H _).le

theorem small_strict (B : Case n) : StrictMono (small B) :=
  strictMono_nat_of_lt_succ (fun _ => HeadClock.lt_next B.H _)

theorem small_pad (B : Case n) {i k : ℕ} (l : i≤k) (x : Stage B) : small B i≤pad B k x :=
  ((small_strict B).monotone l).trans ((pad_strict B k).monotone (HeadClock.zero_le B.H x))

def pairTime (B : Case n) {m : ℕ} (x : Stage B) (j : Fin m) :=
  HullTriangle.rank (pad B m x) (small B j.val)

theorem pair_high (x : Stage B) (j : Fin m) : x≤pairTime B x j :=
  (pad_above B _ _).trans (HullTriangle.rank_grows _ _)

theorem pair_before {x y : Stage B} {i j : Fin m} (h : x<y ∨ x=y ∧ i<j) :
    pairTime B x i<pairTime B y j := by
  apply HullTriangle.rank_lt (small_pad B i.isLt.le _)
  exact h.imp (fun l => pad_strict B _ l) (fun a => ⟨congrArg _ a.1,small_strict B a.2⟩)

def localTime (B : Case n) {m : ℕ} (x : Stage B) (k : Fin m) (y : Stage B) (i : Fin 3) :=
  pairTime B (HullTriangle.rank (pairTime B x k) y) i

theorem local_before {x y a b : Stage B} {k l : Fin m} {i j : Fin 3}
    (g : a≤x) (e : x<y ∨ x=y ∧ (k<l ∨ k=l ∧ (a<b ∨ a=b ∧ i<j))) :
    localTime B x k a i<localTime B y l b j := by
  have v := g.trans (pair_high x k)
  apply pair_before
  rcases e with h|⟨h,t⟩
  · exact .inl (HullTriangle.rank_lt v (.inl (pair_before (.inl h))))
  subst y
  rcases t with u|⟨u,d⟩
  · exact .inl (HullTriangle.rank_lt v (.inl (pair_before (.inr ⟨rfl,u⟩))))
  subst l
  exact d.imp (fun h => HullTriangle.rank_lt v (.inr ⟨rfl,h⟩))
    (fun q => ⟨congrArg _ q.1,q.2⟩)

#print axioms local_before
end
end YNext.Inside.Clock
