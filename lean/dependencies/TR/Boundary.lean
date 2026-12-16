import IBLPShift.Starts
import IBLPShift.Plain
import IBLPShift.Eight

/-! Positions of the last two complete stairs of D[l].
The implementation uses n = l - 2 throughout, so n = 0 is the first
positive level of family comprehension. -/
namespace IBLP.Shift.TR
open WF030 Tiles Tiles.Mode

def slot : ℕ → ℕ
  | 0 => 5
  | n+1 => slot n+(n+1)

def trail : ℕ → List ℕ
  | 0 => [4]
  | n+1 => trail n ++ [slot n]

def layers (n : ℕ) := expand IBLP.D n
def stair (n : ℕ) := family (slot (n+1)) (quad 2 3 (slot n) (slot (n+1))) (trail n)
def start (a b : ℕ) : Line := ⟨3,[2,3,4,a,b],[]⟩
def seed (n : ℕ) := op IBLP.D (n+2)

theorem slot_mono (n : ℕ) : slot n < slot (n+1) := by rw [slot];omega
theorem slot_low (n : ℕ) : 4 < slot n := by
  induction n with
  | zero => decide
  | succ n ih => exact ih.trans (slot_mono n)

theorem slot_formula (n : ℕ) : 2*slot n = 10+n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [slot,Nat.mul_add,ih,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]
    omega

theorem trail_len (n : ℕ) : (trail n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trail,List.length_append,ih];rfl

theorem trail_first (n : ℕ) : ∃ t, trail n=4::t := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨t,e⟩ := ih
    exact ⟨t++[slot n],by rw [trail,e,List.cons_append]⟩

theorem stair_len (n : ℕ) : (stair n).length=n+2 := by
  rw [stair,fam_len,trail_len]

theorem form_first {a b : ℕ} (ha : 4<a) (hb : a<b) (t : List ℕ) :
    ∃ v, family b (quad 2 3 a b) (4::t) = start a b :: v := by
  have e : ordered [2,3,a,b,4] = [2,3,4,a,b] := by
    apply orderedUnique
    · exact List.Perm.cons 2 (List.Perm.cons 3
        (List.perm_append_comm (l₁:=[a,b]) (l₂:=[4])))
    simp;omega
  have m : member b (quad 2 3 a b) (4::t) 0 = start a b := by
    change Line.mk 3 (ordered [2,3,a,b,4]) [] = _
    rw [e];rfl
  rw [family,if_neg (by simp),List.range_succ_eq_map,List.map_cons,m]
  exact ⟨_,rfl⟩

theorem stair_start (n : ℕ) : ∃ t, stair n=start (slot n) (slot (n+1)) :: t := by
  obtain ⟨u,e⟩ := trail_first n
  rw [stair,e]
  exact form_first (slot_low _) (slot_mono _) u

theorem stages (r k : ℕ) :
    (narrow 2).fitted (slot r) (slot (r+1)) (trail r) (k+1) =
    (narrow 2).fitted (slot r) (slot (r+1)) (trail r) k ++ stair (r+k) := by
  induction k generalizing r with
  | zero => simp [fitted,done,more,row,Mode.start,stair]
  | succ k ih =>
    have h : slot (r+1)+(narrow 2).width+(trail r).length = slot (r+1+1) := by
      rw [trail_len,width];change _ = slot (r+1)+(r+1+1);omega
    conv => lhs;rw [fitted]
    conv => rhs;lhs;rw [fitted]
    rw [h]
    change _ ++ (narrow 2).fitted (slot (r+1)) (slot (r+1+1)) (trail (r+1)) (k+1) = _
    rw [ih,List.append_assoc,show r+1+k=r+(k+1) by omega];rfl

theorem layers_next (n : ℕ) : layers (n+1)=layers n++stair n := by
  have h := stages 0 n
  rw [Nat.zero_add n] at h
  rw [layers,layers,D_expand,D_expand,List.append_assoc]
  exact congrArg (IBLP.B ++ ·) h

theorem layers_zero : layers 0=IBLP.B := rfl

theorem layers_len (n : ℕ) : (layers n).length+1=slot (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [layers_next,List.length_append,stair_len];change _=slot (n+1)+(n+1+1);omega

theorem layers_prior (n : ℕ) : four <+: layers n := by
  rw [layers,D_expand]
  exact (leaf_prior 1).trans (List.prefix_append _ _)

theorem layers_road (n : ℕ) : Road (layers n) 3 (trail n) (slot n) := by
  induction n with
  | zero => exact D_road
  | succ n ih =>
    rw [layers_next,stair,trail]
    exact (ih.lift (List.prefix_append _ _)).more (ih.entry (by decide) (layers_len n))

theorem layers_row (n : ℕ) : line (layers (n+1)) (slot (n+1))=start (slot n) (slot (n+1)) := by
  obtain ⟨t,h⟩ := stair_start n
  rw [layers_next,h,←layers_len,lineApp _ _ rfl 0]
  rfl

theorem seed_eq (n : ℕ) : seed n=layers (n+1) := expand_op (by decide) n
theorem seed_path (n : ℕ) : Path IBLP.D (seed n) := below_run (.here _) [n+2]
theorem seed_len (n : ℕ) : (seed n).length+1=slot (n+2) := by rw [seed_eq,layers_len]

def zeros (X : Diagram) (m : ℕ) := run op X (List.replicate m 0)

theorem trim (V W : Diagram) : zeros (V++W) W.length = V := by
  induction W using List.reverseRecOn with
  | nil => simp [zeros,run]
  | append_singleton W a ih =>
    rw [List.length_append,List.length_singleton,← List.append_assoc]
    unfold zeros run at *
    rw [List.replicate_succ,List.foldl_cons,
      show op ((V++W)++[a]) 0 = V++W from List.dropLast_concat]
    exact ih

theorem first_step (n : ℕ) :
    zeros (seed (n+1)) (n+2) = seed n++[start (slot (n+1)) ((seed n).length+1)] := by
  obtain ⟨t,h⟩ := stair_start (n+1)
  have e := stair_len (n+1)
  rw [h,List.length_cons] at e
  have u : t.length=n+2 := by omega
  rw [seed_len,seed_eq,seed_eq,layers_next (n+1),h]
  have a := trim (layers (n+1) ++ [start (slot (n+1)) (slot (n+2))]) t
  rw [u,List.append_assoc] at a
  exact a

#print axioms first_step
end IBLP.Shift.TR
