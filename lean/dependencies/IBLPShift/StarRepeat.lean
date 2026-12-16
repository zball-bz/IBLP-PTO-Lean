import IBLPShift.StarAddress

/-!
Exact iBLP expansion law for the proposed diagram. The integer t is
the number of complete copies, including the first occurrence.
The 1 operation keeps only the initial row of the next group.
-/
namespace IBLP.Shift.Star
open WF030

def offset (t : ℕ) := 10 + 6*t
def packets : ℕ → Diagram
  | 0 => firstTen
  | t+1 => packets t ++ six (offset t)

def latch (b : ℕ) : Line := ⟨1,[b+1,b+7],[]⟩
def raw (t : ℕ) : Diagram := packets (t+1) ++ [latch (offset t)]

@[simp] theorem size (t : ℕ) : (packets t).length = offset t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [packets,List.length_append,ih,show (six (offset t)).length=6 by rfl]
    unfold offset
    omega
theorem adv (t : ℕ) : offset (t+1)=offset t+6 := by unfold offset;omega
theorem active_eq (t : ℕ) : active (raw t) = latch (offset t) := by simp [raw,active]
theorem pure (t : ℕ) : Plain.Pure (raw t) := by rw [Plain.Pure,active_eq];rfl

theorem chord {t : ℕ} (x : ℕ) :
    shiftPt (raw t) x = if x < offset t+1 then x else x+6 := by
  rw [Plain.addr (pure t),active_eq,show (latch (offset t)).pivot=offset t+1 by rfl,
    raw,List.length_append,size,List.length_singleton,adv,show offset t+6+1-(offset t+1)=6 by omega]

theorem shift_rows (t : ℕ) :
    ((six (offset t)) ++ [latch (offset t)]).map (transfer (raw t) (active (raw t))) =
    six (offset (t+1)) ++ [latch (offset (t+1))] := by
  have b : 10 ≤ offset t := Nat.le_add_right _ _
  have j : ∀ x, x ≤ 9 → shiftPt (raw t) x = x := fun x e => by
    rw [chord,if_pos (by omega : x < offset t+1)]
  have l : ∀ i, 1 ≤ i → shiftPt (raw t) (offset t+i) = offset (t+1)+i := by
    intro i e
    rw [chord,if_neg (by omega : ¬offset t + i < offset t+1),adv];omega
  simp only [six,latch,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    Plain.stars (pure t),pushLine,j 0 (by decide),j 1 (by decide),j 2 (by decide),
    j 3 (by decide),j 9 (by decide),l 1 (by decide),l 2 (by decide),l 3 (by decide),
    l 4 (by decide),l 5 (by decide),l 6 (by decide),l 7 (by decide)]

theorem advance (t : ℕ) : copy (raw t) = raw (t+1) := by
  have pass : (raw t).drop ((active (raw t)).pivot-1) = six (offset t) ++ [latch (offset t)] := by
    rw [active_eq,show (latch (offset t)).pivot-1=offset t by rfl,raw,packets,List.append_assoc]
    exact List.drop_left' (by rw [size])
  have z : (raw t).dropLast = packets (t+1) := List.dropLast_concat
  rw [copy,z,pass,shift_rows]
  change _ = (packets (t+1) ++ six (offset (t+1))) ++ [latch (offset (t+1))]
  rw [List.append_assoc]

theorem stage (t : ℕ) : copies Q t = raw t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [copies,ih,advance]

theorem formula (t : ℕ) : expand Q t = packets (t+1) := by
  have f : Frame Q := ⟨(sound030.ofPath path).ready (by decide),(sound030.ofPath path).rows⟩
  rw [Plain.raw (show Plain.Pure Q by rfl) f (clean path),stage,raw,List.dropLast_concat]

theorem full (n : ℕ) : op Q (n+2) = packets (n+2) := by
  rw [expand_op (by decide),formula]

theorem rows_count (n : ℕ) : (op Q (n+2)).length = 10+6*(n+2) := by rw [full,size];rfl

theorem cofinal : R Q = ⨆ n : ℕ, R (packets (n+2)) := by
  rw [expand_lim (sound030.ofPath path) (by decide)]
  simp_rw [full]

#print axioms full
#print axioms cofinal
end IBLP.Shift.Star
