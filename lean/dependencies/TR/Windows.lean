import TR.Anchor

/-! Z n j below uses mathematical subscript n+1, so that n=0 works
without subtraction. Minimal word length is measured from Limit. -/
namespace IBLP.Shift.TR
open WF030
def Z (n j : ℕ) := run op (zeros (seed (n+1)) (n+2)) (List.replicate j 1)
def opsZ (n j : ℕ) := [3,0,n+3] ++ List.replicate (n+2) 0 ++ List.replicate j 1

theorem Z_entry (n j : ℕ) : fromLimit 0 (opsZ n j)=Z n j := by
  rw [fromLimit,opsZ,run,List.foldl_append,List.foldl_append,entry0,List.foldl_cons,List.foldl_cons,
    I030,List.foldl_cons,List.foldl_nil]
  rfl

theorem Z_path (n j : ℕ) : Path IBLP.D (Z n j) :=
  below_run (below_run (seed_path (n+1)) (List.replicate (n+2) 0)) _

theorem Z_add (n j k : ℕ) : Z n (j+k)=run op (Z n j) (List.replicate k 1) := by
  rw [Z,List.replicate_add,run,List.foldl_append];rfl

theorem Z_next (n j : ℕ) : Z n (j+1)=op (Z n j) 1 := by
  rw [Z_add];rfl

theorem Z0 (n : ℕ) :
    Z n 0=seed n++[start (slot (n+1)) ((seed n).length+1)] :=
  first_step n

theorem Z1 (n : ℕ) : Z n 1=anchor (seed n) (slot (n+1)) := by
  have p := Z_path n 0
  rw [Z0] at p
  rw [Z_next n 0,Z0]
  exact first_one (by rw [seed_eq];exact layers_prior _) (by rw [seed_eq];exact layers_road _)
    (sound030.ofPath p)

theorem Z2 (n : ℕ) : Z n 2=stairsOnly n := by
  rw [Z,show List.replicate 2 (1:ℕ)=[1,1] by rfl]
  exact cut2 _

theorem Z3 (n : ℕ) : Z n 3=seed n++[start (slot n) ((seed n).length+1)] := by
  rw [Z_next n 2,Z2,cut3]

theorem Z4 (n : ℕ) : Z n 4=anchor (seed n) (slot n) := by
  have s := Z_path n 3
  rw [Z3] at s
  have d := (layers_road n).lift (show layers n <+: seed n by
    rw [seed_eq,layers_next];exact List.prefix_append _ _)
  rw [Z_next n 3,Z3]
  exact first_one (by rw [seed_eq];exact layers_prior _) d (sound030.ofPath s)

theorem Z5 (n : ℕ) : Z n 5=gate n := by
  rw [Z_add n 3 2,Z_next n 2,Z2,show List.replicate 2 (1:ℕ)=[1,1] by rfl]
  exact cut5 _

theorem Z_form (n j : ℕ) (l : j≤5) : ∃ r, Z n j=seed n++[r] := by
  have a : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,Z0 _⟩
  · rw [Z1,anchor]; exact ⟨_,rfl⟩
  · rw [Z2,stairsOnly]; exact ⟨_,rfl⟩
  · exact ⟨_,Z3 _⟩
  · rw [Z4,anchor]; exact ⟨_,rfl⟩
  · rw [Z5,gate]; exact ⟨_,rfl⟩

theorem Z_desc (n j : ℕ) (h : j≤5) : R (Z n (j+1))<R (Z n j) := by
  obtain ⟨r,p⟩ := Z_form n j h
  rw [Z_next]; exact step_lt (sound030.ofPath (Z_path _ _)) ⟨by rw [p];simp,1,rfl⟩

theorem Z_low (n j : ℕ) (h : j≤5) : R (seed n)<R (Z n j) := by
  obtain ⟨r,p⟩ := Z_form n j h
  exact proper_lt (sound030.ofPath (Z_path _ _)) (by rw [p]; exact List.prefix_append _ _)
    (by rw [p];simp)

theorem Z_upper (n j : ℕ) : R (Z n j)<R (seed (n+1)) := by
  have q : Path (Z n 0) (Z n j) :=
    (sound030.ofPath (Z_path n 0)).paths.mp ⟨List.replicate j 1,by rw [←Z_add,Nat.zero_add]⟩
  have t := Star.down (Z_path n 0) q
  apply t.trans_lt
  have p : Path (seed (n+1)) (Z n 0) :=
    (sound030.ofPath (seed_path (n+1))).paths.mp ⟨List.replicate (n+2) 0,rfl⟩
  rcases pathCases p with e|d
  · have a := congrArg List.length e
    rw [Z0,List.length_append,List.length_singleton,←show layers (n+2)=seed (n+1) from
        (seed_eq _).symm,layers_next,List.length_append,stair_len] at a
    rw [seed_eq] at a
    omega
  exact des_lt (sound030.ofPath (seed_path _)) d

theorem Z_size (n j : ℕ) (h : j≤5) : (Z n j).length=slot (n+2) := by
  obtain ⟨r,p⟩ := Z_form n j h
  rw [p,List.length_append,List.length_singleton,seed_len]

theorem Z_optimal (n j : ℕ) (h : j≤5) :
    fromLimit 0 (opsZ n j)=Z n j ∧ 1+(opsZ n j).length=n+6+j ∧
      ∀ i w, fromLimit i w=Z n j → n+6+j ≤ 1+w.length := by
  refine ⟨Z_entry _ _,by simp [opsZ];omega,?_⟩
  intro i w e
  have a : fromLimit i (w++List.replicate (5-j) 1)=gate n := by
    unfold fromLimit run at e ⊢
    rw [List.foldl_append,e]
    have v := Z_add n j (5-j)
    rw [Nat.add_sub_of_le h,Z5] at v
    exact v.symm
  have b := min_word n i _ a
  rw [List.length_append,List.length_replicate] at b
  omega

theorem hinges (n m : ℕ) :
    op (Z n 1) (m+2)=repeatFrom (seed n) (slot (n+1)) (m+2) ∧
    op (Z n 4) (m+2)=repeatFrom (seed n) (slot n) (m+2) := by
  have s := (sound030.ofPath (seed_path n)).rows
  have h : slot (n+1) ≤ (seed n).length := by
    have a : slot (n+1) < slot (n+2) := slot_mono (n+1)
    have b := seed_len n
    omega
  rw [Z1,Z4]
  exact ⟨anchor_full ⟨seed n,slot (n+1),h,s⟩ (Z1 n ▸ Z_path n 1) _,
    anchor_full ⟨seed n,slot n,(slot_mono n).le.trans h,s⟩ (Z4 n ▸ Z_path n 4) _⟩

#print axioms Z_optimal
#print axioms Z_upper
#print axioms Z_desc
#print axioms hinges
end IBLP.Shift.TR
