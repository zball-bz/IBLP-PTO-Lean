import YCompare.Payment

/-! Unconditional width-three calibration and an initial segment of
the Geometry.read obligations. The width-three upper bound uses the
new interval/weight argument and only the original definition of a
round, with arbitrarily many preparations and strictly shorter trim. -/
namespace YCompare.Meter
open OneY.PairPTO Ordinal
open scoped Ordinal
variable {w : Weight} {m n c u : ℕ} {D E : Scores} {f : ℕ → ℕ}

theorem carry (p : Scores.Prepare 1 n D m E f) (i : Interval D n)
    (j : Unit D n) (s : Safe D n w) :
    Interval E m ∧ Unit E m ∧ ∃ v, Safe E m v ∧ total v m=total w n := by
  induction p with
  | refl => exact ⟨i,j,w,s,rfl⟩
  | @step l F g c u k r _ cu ul hk pay ih =>
    obtain ⟨a,b,h,q,e⟩ := ih
    obtain rfl : k=0 := by omega
    obtain rfl : r=0 := by have := b _ _ cu ul;omega
    exact ⟨a.copy cu ul pay,b.copy cu ul,_,q.copy a cu ul pay,(cost_copy q a cu ul pay).trans e⟩

theorem budget (p : Acc (R 1) (n,D)) (i : Interval D n) (j : Unit D n) (s : Safe D n w) :
    p.rank ≤ total w n := by
  suffices aux : ∀ x : ℕ × Scores, ∀ p : Acc (R 1) x, ∀ v, Interval x.2 x.1 →
      Unit x.2 x.1 → Safe x.2 x.1 v → p.rank ≤ total v x.1 from aux _ p w i j s
  intro x a
  induction a with
  | intro x _ ih =>
    intro v h l e
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨⟨k,G⟩,p'⟩
    apply Order.succ_le_iff.mpr
    have q := ih (k,G) p'
    obtain ⟨r,F,g,t,b,u⟩ := p'
    change G=F at u
    subst G
    obtain ⟨a,y,z,d,w⟩ := carry t h l e
    have cut : Interval F k :=
      ⟨a.valid.trim b.le,fun {_ _ _} u v r p => a.full u v (r.trans b) p⟩
    have cap : Unit F k := fun _ _ i m => y _ _ i (m.trans b)
    exact (q z cut cap (d.trim b.le)).trans_lt ((strict z b (d.pos b)).trans_eq w)

theorem small (p : Acc (R 1) (n,D)) (i : Interval D n) (j : Unit D n) :
    p.rank < epsilonAbove 0 :=
  (budget p i j (initial_safe D n)).trans_lt (initial_small n)

theorem upper_three (a : Acc (R 1) (start 3)) : a.rank ≤ epsilonAbove 0 := by
  rw [Acc.rank_eq,Ordinal.iSup_le_iff]
  rintro ⟨⟨m,E⟩,q⟩
  obtain ⟨g,b⟩ := first_cut (m:=m) (E:=E) q
  exact Order.succ_le_iff.mpr (small (n:=m) (D:=E) (a.inv q) g b)

theorem lower_at {n : ℕ} (h : n=2) :
    epsilonAbove 0 ≤ roundRank (s:=1) (by decide) (n+1) := by
  have e : rho (powerWord 1 n)=epsilonAbove 0 := by
    subst n
    exact Eq.trans (congrArg rho Flat.root_actual).symm Flat.epsilon_zero.1
  exact Eq.trans_le e.symm (power_le_round (native_pays 1) (by decide) n)

theorem lower_three : epsilonAbove 0 ≤ roundRank (s:=1) (by decide) 3 := by
  have aux (m n : ℕ) (h : n=2) (e : m=n+1) :
      epsilonAbove 0 ≤ roundRank (s:=1) (by decide) m := e.symm ▸ lower_at h
  exact aux 3 2 rfl rfl

theorem via_rank {s : ℕ} (p : 0<s) (n : ℕ) (b : Ordinal.{0})
    (h : ∀ a : Acc (R s) (start n), a.rank ≤ b) : roundRank p n ≤ b :=
  h (round_accessible p n)

theorem three : roundRank (s:=1) (by decide) 3=epsilonAbove 0 :=
  le_antisymm (via_rank (s:=1) (by decide) 3 _ upper_three) lower_three

theorem no_pay (z : Two.Zero 0 n D) (p : Scores.Prepare 1 n D m E f) : m=n ∧ E=D := by
  induction p with
  | refl => exact ⟨rfl,rfl⟩
  | @step l F g c u k r _ cu ul hk pay ih =>
    obtain rfl : k=0 := by omega
    obtain ⟨rfl,rfl⟩ := ih
    exact (z cu ul (by omega)).elim

theorem finite (z : Two.Zero 0 n D) (p : Acc (R 1) (n,D)) : p.rank ≤ (n : Ordinal) := by
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨⟨r,F⟩,q⟩
    obtain ⟨m,G,t,b,u,h⟩ := q
    change F=G at h
    subst G
    obtain ⟨l,e⟩ := no_pay z b
    change r<m at u
    subst m F
    have new : Two.Zero 0 r D := fun {_ _} a j => z a (j.trans u)
    exact Order.succ_le_iff.mpr ((ih _ u new _).trans_lt (Nat.cast_lt.mpr u))

theorem two :
    roundRank (s:=1) (by decide) 2=ω := by
  apply le_antisymm
  · apply via_rank
    intro acc
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨⟨m,E⟩,q⟩
    obtain ⟨_,_,_,z,_⟩ := Two.first (s:=0) q
    have h := acc.inv (y:=(m,E)) q
    exact Order.succ_le_iff.mpr ((finite z h).trans_lt (natCast_lt_omega0 _))
  have grow (k : ℕ) (p : 0<k) :
      ω ≤ roundRank (s:=1) (by decide) (k+1) := by
    have one : 1 ≤ roundRank (s:=1) (by decide) k := by
      simpa only [Order.succ_eq_add_one,zero_add] using
        Order.succ_le_iff.mpr (show (0:Ordinal.{0}) < roundRank (s:=1) (by decide) k from
          bot_le.trans_lt (roundRank_strict (s:=1) (by decide) p))
    exact (opow_one ω).symm.trans_le
      ((opow_le_opow_right omega0_pos one).trans (roundRank_growth (s:=1) (by decide) k))
  have move (m k : ℕ) (p : 0<k) (e : m=k+1) :
      ω ≤ roundRank (s:=1) (by decide) m := e.symm ▸ grow k p
  exact move 2 1 (by decide) rfl

theorem aligned : roundRank (s:=1) (by decide) 3 = rho (powerWord 1 2) ∧
    roundRank (s:=1) (by decide) 3 = IBLP.Shift.R Flat.pair := by
  exact ⟨three.trans (Flat.epsilon_zero.1.symm.trans (congrArg rho Flat.root_actual)),
    three.trans Flat.epsilon_zero.2.symm⟩

#print axioms budget
#print axioms small
#print axioms two
#print axioms three
#print axioms aligned
end YCompare.Meter
