/-
Adapted from PairPTO/ScriptBox.lean in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
The free table update replaces the geometric update.
-/
import Carry.Serial

namespace OneY.PairPTO.Window.Relax.Serial
open Scripts (Cmd State Program Box legal read pack cut cutB read_pack pack_congr legal_pack cutB_pack)
def fireB (s : Nat) (q : Cmd) (z : Option Box) : Option Box :=
  z.bind fun b => if legal s q (read b) then some (pack s (advance s q (read b))) else none

def runB (s : Nat) (p : List Cmd) (z : Option Box) : Option Box :=
  p.foldr (fireB s) z

def finishB (s : Nat) (a : Nat) (z : Option Box) : Option Box :=
  (Encodable.decode (α := Program) a).bind fun p => cutB s p.2 (runB s p.1 z)

def evalB (s : Nat) (p : List Nat) (z : Option Box) : Option Box :=
  p.foldl (fun w a => finishB s a w) z

variable {s i n c u k j x y : Nat} {D : Scores} {q : Cmd}

theorem visible_copy (hi : i < s) (hcu : c < u) (hu : u < n) (hxy : x ≤ y)
    (hy : y < n+(u-c)) :
    update (s-1) (read (pack s (n,D))).2 c u k j i x y = update (s-1) D c u k j i x y := by
  unfold update
  split
  · unfold Prices.copy Price.copy
    by_cases ly : y<u
    · rw [if_pos ly,if_pos ly,read_pack hi hxy (ly.trans hu)]
    have l : y-(u-c)<n := by omega
    rw [if_neg ly,if_neg ly]
    by_cases a : x<c
    · rw [if_pos a,if_pos a,read_pack hi (by omega : x≤y-(u-c)) l]
    rw [if_neg a,if_neg a]
    by_cases b : x<u
    · rw [if_pos b,if_pos b,Price.seam,Price.seam,read_pack hi b.le hu,
        read_pack hi (by omega : c≤y-(u-c)) l]
    rw [if_neg b,if_neg b,read_pack hi (by omega : x-(u-c)≤y-(u-c)) l]
  exact Scripts.copy_pack hi hcu hu hxy hy

theorem fireB_pack (s : Nat) (q : Cmd) (z : Option State) :
    fireB s q (z.map (pack s)) = (fire s q z).map (pack s) := by
  rcases z with _ | ⟨n,D⟩
  · rfl
  simp only [fireB,fire,Option.map_some,Option.bind_some]
  by_cases h : legal s q (n,D)
  · rw [if_pos (legal_pack.mpr h),if_pos h,Option.map_some]
    apply congrArg some
    exact pack_congr fun _ _ _ hi hxy hy => visible_copy hi h.1 h.2.1 hxy hy
  · rw [if_neg (fun g => h (legal_pack.mp g)),if_neg h]
    rfl

theorem runB_pack (s : Nat) (p : List Cmd) (z : Option State) :
    runB s p (z.map (pack s)) = (run s p z).map (pack s) := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    change fireB s q (runB s p (z.map (pack s))) = (fire s q (run s p z)).map (pack s)
    rw [ih,fireB_pack]

theorem finishB_pack (s a : Nat) (z : Option State) :
    finishB s a (z.map (pack s)) = (finish s a z).map (pack s) := by
  unfold finishB finish
  cases Encodable.decode (α := Program) a with
  | none => rfl
  | some p => simp only [Option.bind_some,runB_pack,cutB_pack]

theorem evalB_pack (s : Nat) (p : List Nat) (z : Option State) :
    evalB s p (z.map (pack s)) = (eval s p z).map (pack s) := by
  induction p generalizing z with
  | nil => rfl
  | cons i p ih =>
    change evalB s p (finishB s i (z.map (pack s))) = (eval s p (finish s i z)).map (pack s)
    rw [finishB_pack,ih]

#print axioms evalB_pack
end OneY.PairPTO.Window.Relax.Serial
