import GapNext.TwinBook

/-! Each child carries an ordinal sum in physical order. Its summands are powers of omega at the ranks of later overlapping children. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

noncomputable section
open Classical

noncomputable def total (f : ℕ → O) : ℕ → O :=
  Nat.rec 1 (fun i a => a+f i)

theorem total_succ (f : ℕ → O) (n : ℕ) : total f (n+1)=total f n+f n := rfl

variable {f g : ℕ → O}

theorem total_inc (f : ℕ → O) : Monotone (total f) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [total_succ]
  exact le_self_add

theorem total_compare (b : ∀ z, z<n → f z≤g z) : total f n≤total g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [total_succ,total_succ]
    exact add_le_add (ih fun z v => b z (v.trans (Nat.lt_succ_self _))) (b n (Nat.lt_succ_self _))

theorem total_flat (l : m≤n) (e : ∀ z, m≤z → z<n → f z=0) : total f n=total f m := by
  induction l with
  | refl => rfl
  | @step n l ih =>
    rw [total_succ,e n l (Nat.lt_succ_self _),add_zero]
    exact ih fun z p q => e z p (q.trans (Nat.lt_succ_self _))

theorem total_shift (h : total g (u+1)≤total f (c+1)) (l : c≤u)
    (t : ∀ z, c<z → z≤u → g (old c u z)≤f z) :
    total g (u+(u-c)+1)≤total f (u+1) := by
  have p (d : ℕ) (v : d≤u-c) : total g (u+d+1)≤total f (c+d+1) := by
    induction d with
    | zero => exact h
    | succ d ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc c,total_succ,total_succ]
      have e := t (c+d+1) (by omega) (by omega)
      rw [old_of_ge (by omega),show c+d+1+(u-c)=u+d+1 by omega] at e
      exact add_le_add (ih (by omega)) e
  have r := p (u-c) le_rfl
  rwa [Nat.add_sub_of_le l] at r

namespace Book
variable (G : Book)

def coin (n : ℕ) (D : Scores) (a t z : ℕ) : O :=
  if Pair n D a t z then ω ^ (G.token n D z) else 0

def mass (n : ℕ) (D : Scores) (a t : ℕ) : O := total (G.coin n D a t) n

theorem mass_min : 1≤G.mass n D a t := total_inc _ (Nat.zero_le n)

theorem coin_equal (e : Pair n D a t z) :
    G.coin n D a t z=ω ^ (G.token n D z) := if_pos e

theorem coin_plus (e : Pair n D a t z) : 0<G.coin n D a t z := by
  rw [G.coin_equal e]
  exact opow_pos _ omega0_pos

theorem coin_le {w : ℕ} (r : Pair n D a t z → Pair m E b v w ∧
    G.token n D z≤G.token m E w) : G.coin n D a t z ≤ G.coin m E b v w := by
  by_cases h : Pair n D a t z
  · obtain ⟨e,p⟩ := r h
    rw [G.coin_equal h,G.coin_equal e]
    exact (isNormal_opow one_lt_omega0).monotone p
  rw [coin,if_neg h]
  exact bot_le

theorem cutMass (g : G.fits n D) (l : m≤n) (a t : ℕ) :
    G.mass m D a t≤G.mass n D a t := by
  apply le_trans _ (total_inc (G.coin n D a t) l)
  exact total_compare fun _ _ => G.coin_le fun e => ⟨pair_mono e l,(G.cut g l).2 ⟨_,_,e⟩⟩

theorem readMass (g : G.fits n D) (h : Agree n D E) (a t : ℕ) :
    G.mass n E a t≤G.mass n D a t := by
  apply total_compare
  intro z _
  apply G.coin_le
  intro e
  have p := Agree.pair h.symm e
  exact ⟨p,((G.transfer g h).2 ⟨_,_,p⟩).le⟩

theorem plain (g : G.fits n D) (e : Second n D t) (a : ℕ) :
    G.mass n D a t=1 := by
  refine total_flat (Nat.zero_le _) ?_
  intro z _ _
  rw [coin,if_neg]
  intro v
  exact v.low.ne' ((G.core g).no_third e v.last v.first.lt v.lt)

#print axioms plain
end Book
end
end Twin
end GapStudy.GapNext.Leaf
