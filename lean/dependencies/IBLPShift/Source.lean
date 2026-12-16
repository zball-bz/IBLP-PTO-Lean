import IBLPShift.Copy

/-! Row invariants for the unscanned suffix. No property of the
second or third order theories enters these lemmas. -/
namespace IBLP.Shift
open WF030
variable {X Y : Diagram} {r : Line} {m n i j u v : Nat}

def Kind (r : Line) := (r.period=1 → r.count≤2) ∧ (r.count=1 → r.period=1)
def Kinds (X : Diagram) := ∀ r∈X, Kind r

def GoodStars (X : Diagram) := ∀ i, 0<i → i≤X.length →
  ∀ b∈(line X i).marks, Interior (line X i) b

structure Source (r : Line) (n : Nat) : Prop where
  sh : Shape r n
  window : ∀ b∈r.marks, Interior r b
  kind : Kind r

def Suffix (n : Nat) (U : Diagram) :=
  ∀ j, 0<j → j≤U.length → Source (line U j) (n+j)

theorem Kinds.copy (h : Kinds X) : Kinds (IBLP.copy X) := by
  intro r a
  rcases List.mem_append.mp a with q|t
  · rw [List.dropLast_eq_take] at q; exact h r (List.mem_of_mem_take q)
  obtain ⟨s,p,rfl⟩ := List.mem_map.mp t
  unfold Kind
  rw [transferCount]
  exact h _ (List.mem_of_mem_drop p)

theorem Kinds.copies (h : Kinds X) (i : Nat) : Kinds (IBLP.copies X i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih.copy

theorem star_copy (h : Bare X m) (w : GoodStars X) : GoodStars (copy X) := by
  intro i p e
  by_cases t : i<X.length
  · rw [h.kept p t]
    exact w i p (by omega)
  exact (h.advance.ink i (by rw [h.ready.nextPivot h.ctrl];omega) e).window

theorem star_all (h : Bare X m) (w : GoodStars X) (i : Nat) : GoodStars (copies X i) := by
  induction i with
  | zero => exact w
  | succ i ih => exact star_copy (h.all i) ih

theorem get_mem (p : 0<i) (l : i≤X.length) : line X i∈X := by
  rw [line,List.getElem?_eq_getElem (by omega),Option.getD_some]
  exact List.getElem_mem _

theorem originals (h : Sound X) (w : Kinds X) (p : 0<(active X).pivot) (i : Nat) :
    Suffix X.dropLast.length ((copies X i).dropLast.drop (X.length-1)) := by
  have b := (Complete.bare ⟨h,h.indexed⟩ (h.ready p))
  have d := star_all b (fun _ a t => (h.indexed _ a t).window) i
  intro j a e
  rw [List.length_drop,List.length_dropLast] at e
  rw [List.length_dropLast]
  have v : line ((copies X i).dropLast.drop (X.length-1)) j =
      line (copies X i) (X.length-1+j) := by
    rw [line,List.getElem?_drop,List.getElem?_dropLast,if_pos (by omega),line,
      show X.length-1+j-1=X.length-1+(j-1) by omega]
  rw [v]
  exact ⟨(b.all i).rows _ (by omega) (by omega),d _ (by omega) (by omega),
    w.copies _ _ (get_mem (by omega) (by omega))⟩

theorem Source.nostar (h : Source r n) (l : r.count ≤ 2) : r.marks=[] := by
  apply Classical.byContradiction
  intro e
  obtain ⟨b,g⟩ := List.exists_mem_of_ne_nil _ e
  have := ((h.window b g).data h.sh).2.2.2.2.2.2.2
  omega

theorem Source.raise (h : Source r n) (v : Nat) (l : m<n) :
    Source (raiseAfter m v r) (n+v) := by
  let f := fun i => if m<i then i+v else i
  have strict (i j : Nat) (e : i<j) : f i < f j := by unfold f; split <;> split <;> omega
  have same : Mapped f r (raiseAfter m v r) := ⟨rfl,rfl⟩
  have sh : Shape (raiseAfter m v r) (n+v) := by
    refine ⟨h.sh.inc.map f strict,?_,h.sh.pos,?_,?_⟩
    · rw [same.pts,List.getLast?_map,h.sh.last,Option.map_some,show f n=n+v by exact if_pos l]
    · rw [same.len]; exact h.sh.len
    rw [same.count];exact h.sh.kind
  refine ⟨sh,?_,by unfold Kind;rw [same.count];exact h.kind⟩
  intro z a
  obtain ⟨b,c,rfl⟩ := List.mem_map.mp a
  exact (same.star h.sh sh (h.window b c)).1

theorem Suffix.hd (h : Suffix m (r::X)) : Source r (m+1) := h 1 (by decide) (by simp)

def remainder (n : Nat) (T : List Nat) (X : Diagram) :=
  if T.isEmpty then X else X.map (raiseAfter n T.length)

theorem family_length (n : Nat) (r : Line) (T : List Nat) :
    (family n r T).length=T.length+1 := by
  by_cases z : T=[]
  · subst T; rfl
  simp [family,z]

theorem Suffix.step {r' : Line} {T : List Nat} (h : Suffix Y.length (r::X)) :
    Suffix (Y++family (Y.length+1) r' T).length (remainder (Y.length+1) T X) := by
  intro j p e
  have l : j≤X.length := by simpa only [remainder, apply_ite List.length,
    List.length_map,ite_self] using e
  have before : Source (line X j) (Y.length+(j+1)) := by
    have c := h (j+1) (by omega) (by simp;omega)
    rw [line,Nat.add_sub_cancel,List.getElem?_cons,if_neg (by omega)] at c
    exact c
  rw [List.length_append,family_length,remainder]
  split
  · rename_i w
    rw [List.isEmpty_iff.mp w,List.length_nil]
    simpa only [Nat.add_assoc,Nat.add_comm 1 j] using before
  rw [line,List.getElem?_map,List.getElem?_eq_getElem (by omega),Option.map_some,Option.getD_some]
  rw [line,List.getElem?_eq_getElem (by omega),Option.getD_some] at before
  rw [show Y.length+(T.length+1)+j=Y.length+(j+1)+T.length by omega]
  exact before.raise _ (by omega)

#print axioms originals
#print axioms Suffix.step
end IBLP.Shift
