import Carry.Maximum

/-! The two deterministic per-pair choices still disagree.
For every r > 0 the same state is reached by maximum payments in
both games, starting at width 2. Their available pairs then differ. -/
namespace OneY.PairPTO.Window.Relax.Priority
variable {r n m k j i p q l : ℕ} {D : Scores} {g : Bool}

def First (r k : ℕ) (D : Scores) :=
  (∀ i, i≤r → D i 0 0=1) ∧ ∀ i, i≤r → D i 0 1=if i≤k then 1 else 0

theorem First.max (a : First r k D) (h : k≤r) (g : Bool) :
    Max g r D 0 1 k 0 := by
  refine ⟨⟨h,by rw [a.2 k h, if_pos le_rfl],fun _ => .inr ⟨le_rfl,a.1 k h⟩⟩,?_⟩
  rintro i p ⟨hi,b,_⟩
  rw [a.2 i hi] at b
  unfold Before
  split at b <;> omega

theorem First.less (a : First r (k+1) D) (h : k+1≤r) :
    First r k (update r D 0 1 (k+1) 0) := by
  refine ⟨fun i hi => (keep (by decide) (by decide)).trans (a.1 i hi),?_⟩
  intro i hi
  rw [formula hi h]
  simp only [Nat.lt_irrefl,if_false,if_pos (show 0<1 by decide),
    a.2 i hi,show 1-(1-0)=0 by decide]
  have one : 1≤row r 0 1 i D 0 0 := by
    unfold row;split <;> simp [a.1 i hi,Price.liftPrice]
  unfold Prices.cap; split_ifs <;> omega

def Joint (r n : ℕ) (D : Scores) := ∀ g, Script g true r 2 Scores.initial n D

theorem front (r m : ℕ) (hm : m≤r) :
    ∃ D, Joint r (2+m) D ∧ First r (r-m) D := by
  induction m with
  | zero =>
    refine ⟨_,fun _ => .refl,fun _ _ => rfl,?_⟩
    intro i hi;rw [Nat.sub_zero, if_pos hi]; rfl
  | succ m ih =>
    obtain ⟨D,b,v⟩ := ih (by omega)
    let k := r-(m+1)
    rw [show r-m=k+1 by unfold k;omega] at v
    have h : k+1≤r := by omega
    refine ⟨_,fun g => ?_,v.less h⟩
    exact .more (b g) (by decide) (by omega) (v.max h g).1 (fun _ => v.max h g)

def Second (r : ℕ) (D : Scores) :=
  D 0 0 1=0 ∧ D 0 1 1=2 ∧ ∀ i, i≤r → D i 1 2=if i=0 then 2 else 0

theorem enter (a : First r 0 D) (h : 0<r) :
    Second r (update r D 0 1 0 0) := by
  have p := a.1 0 h.le
  refine ⟨?_,?_,?_⟩
  · rw [formula h.le h.le]; rfl
  · rw [formula h.le h.le];simp [row,h,Price.liftPrice,p]
  intro i hi
  rw [formula hi h.le]
  by_cases z : i=0
  · subst i
    simp [row,h,Price.liftPrice,a.2 0 hi]
  have l : ¬i≤0 := by omega
  simp [row,Price.liftPrice,z]
  split <;> simp [a.2 i hi,l]

theorem Second.max (a : Second r D) (g : Bool) : Max g r D 1 2 0 1 := by
  refine ⟨⟨by omega,by rw [a.2.2 0 (by omega), if_pos rfl],fun _ => .inr ⟨le_rfl,a.2.1⟩⟩,?_⟩
  rintro i p ⟨hi,b,_⟩
  rw [a.2.2 i hi] at b
  unfold Before
  split at b <;> omega

theorem finish (a : Second r D) (h : 0<r) :
    let E := update r D 1 2 0 1
    Max false r E 1 2 0 0 ∧ ∀ k p, ¬Ok true r E 1 2 k p := by
  let E := update r D 1 2 0 1
  have z : E 0 0 1=0 := (keep (by decide) (by decide)).trans a.1
  have b (i) (hi : i≤r) : E i 1 2=if i=0 then 1 else 0 := by
    unfold E;rw [formula hi h.le]
    by_cases e : i=0
    · subst i
      simp [Prices.cap,row,h,Price.liftPrice,a.2.1,a.2.2 0 hi]
    simp [Prices.cap,e]
  have only {g k p} (q : Ok g r E 1 2 k p) : k=0 ∧ p=0 := by
    have val := q.2.1
    rw [b _ q.1] at val
    split at val <;> omega
  refine ⟨⟨⟨h.le,?_,by simp⟩,?_⟩,?_⟩
  · exact (b 0 h.le).ge
  · intro k p q
    obtain ⟨rfl,rfl⟩ := only q
    exact .inr ⟨rfl,le_rfl⟩
  intro k p q
  obtain ⟨rfl,rfl⟩ := only q
  have fail := (q.2.2 rfl).resolve_left h.ne
  exact Nat.zero_ne_one (z.symm.trans fail.2)

theorem disagree (r : ℕ) (h : 0<r) :
    ∃ E, Joint r (2+r+2) E ∧ Max false r E 1 2 0 0 ∧ ∀ k p, ¬Ok true r E 1 2 k p := by
  obtain ⟨D,b,f⟩ := front r r le_rfl
  rw [Nat.sub_self] at f
  have a := enter f h
  refine ⟨_,fun g => ?_,finish a h⟩
  have l := f.max h.le g
  exact .more (.more (b g) (by decide) (by omega) l.1 (fun _ => l))
    (by decide) (by omega) (a.max g).1 (fun _ => a.max g)

#print axioms disagree
end OneY.PairPTO.Window.Relax.Priority
