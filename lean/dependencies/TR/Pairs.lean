import TR.Latch
import IBLPShift.StarCut

/-! Closed forms for both two-point controls and the strict position
of the lower one. -/
namespace IBLP.Shift.TR
open WF030

def stem : ℕ → Diagram
  | 0 => four
  | n+1 => layers n
def small : ℕ → Diagram
  | 0 => [quad 2 3 4 5]
  | n+1 => stair n

def pair (n : ℕ) := small n ++ stair n
def paired (n m : ℕ) := series (stem n) (pair n) m
def singles (n m : ℕ) := series (layers n) (stair n) m

theorem initial (n : ℕ) : layers n=stem n++small n := by
  cases n with
  | zero => rfl
  | succ n => exact layers_next n

theorem before (n : ℕ) : (stem n).length+1=slot n := by
  cases n with
  | zero => rfl
  | succ n => exact layers_len n

theorem small_len (n : ℕ) : (small n).length=n+1 := by
  cases n with
  | zero => rfl
  | succ n => exact stair_len n

theorem pair_len (n : ℕ) : (pair n).length=2*n+3 := by
  rw [pair,List.length_append,small_len,stair_len];omega

theorem pair_eq (n : ℕ) : seed n=stem n++pair n := by
  rw [seed_eq,layers_next,initial n,List.append_assoc];rfl

theorem gate_latch (n : ℕ) : gate n=latch (stem n) (pair n) := by
  rw [gate,pair_eq,←before];rfl

theorem stairs_latch (n : ℕ) : stairsOnly n=latch (layers n) (stair n) := by
  rw [stairsOnly,seed_eq,layers_next,←layers_len];rfl

theorem gate_zero (n : ℕ) : op (gate n) 0=seed n := List.dropLast_concat

theorem paired_law (n m : ℕ) : op (gate n) (m+2)=paired n (m+2) := by
  rw [gate_latch]
  exact full_latch (gate_latch n ▸ gate_path n) m

theorem singles_law (n m : ℕ) : op (stairsOnly n) (m+2)=singles n (m+2) := by
  rw [stairs_latch]
  exact full_latch (stairs_latch n ▸ stairs_path n) m

theorem paired_len (n m : ℕ) :
    (op (gate n) (m+2)).length=(seed n).length+(m+1)*(2*n+3) := by
  rw [paired_law,paired,series_len,pair_eq,List.length_append,pair_len,Nat.succ_mul (m+1)]
  omega

theorem singles_len (n m : ℕ) :
    (op (stairsOnly n) (m+2)).length=(seed n).length+(m+1)*(n+2) := by
  rw [singles_law,singles,series_len,seed_eq,layers_next,List.length_append,stair_len,
    Nat.succ_mul (m+1)]
  omega

theorem cofinal (n : ℕ) : R (gate n)=⨆ j : ℕ, R (paired n (j+2)) := by
  rw [gate_latch]
  exact limit_latch (gate_latch n ▸ gate_path n)

theorem cofinal_singles (n : ℕ) : R (stairsOnly n)=⨆ j : ℕ, R (singles n (j+2)) := by
  rw [stairs_latch]
  exact limit_latch (stairs_latch n ▸ stairs_path n)

theorem below_single (n : ℕ) : R (gate n)<R (stairsOnly n) := by
  have p := stairs_path n
  have s := sound030.ofPath p
  have h := step_lt s (Y:=op (stairsOnly n) 1) ⟨by simp [stairsOnly],1,rfl⟩
  have t := p.next 1 (s.always 1)
  have w : Path (op (stairsOnly n) 1) (gate n) :=
    (s.next 1).paths.mp ⟨[1,1],cut5 n⟩
  exact (Star.down t w).trans_lt h

theorem single_upper (n : ℕ) : R (stairsOnly n)<R (seed (n+1)) := by
  let X := zeros (seed (n+1)) (n+2)
  have p : Path IBLP.D X := below_run (seed_path (n+1)) (List.replicate (n+2) 0)
  have s := sound030.ofPath p
  have a : R X ≤ R (seed (n+1)) := Star.down (seed_path _) <|
    (sound030.ofPath (seed_path (n+1))).paths.mp ⟨_,rfl⟩
  have e : X≠[] := by rw [show X=_ from first_step n];simp
  have v := step_lt s (Y:=op X 1) ⟨e,1,rfl⟩
  have b : Path (op X 1) (stairsOnly n) := (s.next 1).paths.mp ⟨[1],cut2 n⟩
  exact (Star.down (p.next 1 (s.always 1)) b).trans_lt (v.trans_le a)

theorem location (n : ℕ) :
    R (seed n)<R (gate n) ∧ R (gate n)<R (stairsOnly n) ∧
    R (stairsOnly n)<R (seed (n+1)) :=
  ⟨gate_low n,below_single n,single_upper n⟩

#print axioms paired_law
#print axioms singles_law
#print axioms paired_len
#print axioms cofinal
#print axioms location
end IBLP.Shift.TR
