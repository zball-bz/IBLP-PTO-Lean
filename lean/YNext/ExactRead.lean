import YNext.ExactTail

/-! A decidable pair of inverse algorithms on all integer seeds
with arbitrarily long successor suffixes. These read the actual
syntax of each input and return none outside this family. -/
namespace YNext.Book.Fixed
open IBLP IBLP.WF030 IBLP.Shift OneY.PairPTO
open OneY.Numeric (GeneratedExpr)
variable {X : Diagram} {u : GeneratedExpr} {d j i h : ℕ}

def word (d j : ℕ) := raised^[j] (seedWord (d+2))
def diagram (d j : ℕ) := bump^[j] (Bands.X d)

theorem values (d j : ℕ) : (word d j).val.values=[1,d+3]++List.replicate j 1 :=
  (blocks d j).2.2

theorem rank (d j : ℕ) : Shift.R (diagram d j)=rho (word d j) := (blocks d j).2.1

theorem valid (d j : ℕ) : Path D (diagram d j) := (blocks d j).1

theorem length (d j : ℕ) : (diagram d j).length=(Bands.X d).length+j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [diagram,Function.iterate_succ_apply',bump,List.length_append,List.length_singleton]
    exact congrArg (·+1) ih

def readWord (u : GeneratedExpr) : Option Diagram :=
  let d := (u.val.values[1]?.getD 0)-3
  let j := u.val.values.length-2
  if u.val.values=(word d j).val.values then some (diagram d j) else none

theorem word_ok (d j : ℕ) : readWord (word d j)=some (diagram d j) := by
  simp [readWord,values]

theorem word_sound (p : readWord u=some X) : ∃ d j, X=diagram d j ∧ u=word d j := by
  unfold readWord at p
  dsimp only at p
  split at p
  · rename_i e
    exact ⟨_,_,(Option.some.inj p).symm,values_ext e⟩
  contradiction

def search (X : Diagram) : ℕ→Option GeneratedExpr
  | 0 => none
  | d+1 =>
    let j := X.length-(Bands.X d).length
    if (d+1)*(d+2)+2≤X.length ∧ X=diagram d j then some (word d j) else search X d

def readDiagram (X : Diagram) := search X (X.length+1)

theorem search_sound (p : search X h=some u) : ∃ d j, X=diagram d j ∧ u=word d j := by
  induction h with
  | zero => contradiction
  | succ h ih =>
    rw [search] at p
    split at p
    · rename_i e
      exact ⟨_,_,e.2,(Option.some.inj p).symm⟩
    exact ih p

theorem search_ok (p : d<h) : search (diagram d j) h=some (word d j) := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [search]
    split
    · rename_i e
      exact congrArg some (rho_inj ((rank _ _).symm.trans
        ((congrArg Shift.R e.2).symm.trans (rank _ _))))
    next e =>
      rcases (Nat.le_of_lt_succ p).lt_or_eq with l|rfl
      · exact ih l
      exact (e (by rw [length,Nat.add_sub_cancel_left];exact ⟨(Bands.X_len d).symm.trans_le (Nat.le_add_right _ _),rfl⟩)).elim

theorem diagram_ok (d j : ℕ) : readDiagram (diagram d j)=some (word d j) := by
  apply search_ok
  rw [length,←show Bands.a d=(Bands.X d).length from rfl,Bands.X_len]
  rw [Nat.mul_add,Nat.mul_succ]
  omega

theorem exact_on : readWord u=some X ↔ readDiagram X=some u := by
  constructor
  · intro p
    obtain ⟨d,j,rfl,rfl⟩ := word_sound p
    exact diagram_ok ..
  intro p
  obtain ⟨d,j,rfl,rfl⟩ := search_sound p
  exact word_ok ..

theorem correct (p : readWord u=some X) : Path D X ∧ Shift.R X=rho u := by
  obtain ⟨d,j,rfl,rfl⟩ := word_sound p
  exact ⟨valid ..,rank ..⟩

/-- The old embedding already overshoots at *each* integer
successor. The explicit single-row operation is therefore necessary. -/
theorem changed (d : ℕ) :
    Shift.R (diagram d 1)<Shift.R (translate (word d 1)) := by
  obtain ⟨p,q,r⟩ := skipped_interval (d:=d+1) (h:=firstWidth (d+1)) le_rfl
  rw [base_succ,translate_seed,band_exact] at p
  rw [base_succ] at r
  rw [rank]
  change rho (raised (seedWord (d+2)))<_
  rw [raised_eq]
  exact (Order.succ_le_iff.mpr p).trans_lt (q.trans r)

#print axioms changed
#print axioms exact_on
#print axioms correct
end YNext.Book.Fixed
