import IBLPShift.Source

/-! Freezing marks and consulting the old journal commute with an attachment. -/
namespace IBLP.Shift
open WF030
variable {X : Diagram} {r : Line} {n t x y m : Nat}

theorem flat_same {f g : Nat → List Nat} {l : List Nat}
    (h : ∀ i∈l, f i=g i) : l.flatMap f=l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h _ (by simp),ih (fun i v => h i (by simp [v]))]

theorem chase_pos (a : y∈chase X t m x) : t<y := by
  induction m generalizing x with
  | zero => contradiction
  | succ m ih =>
    rw [chase] at a
    split at a
    · contradiction
    rcases List.mem_cons.mp a with rfl|e
    · omega
    exact ih e

theorem last_pos (h : Source r n) (m : x∈r.marks) :
    ∃ z, 0<z ∧ (trace X r x).getLast?=some z := by
  have a := (h.window x m).data h.sh
  have l : r.paired x < x :=
    Nat.lt_trans (Nat.lt_of_lt_of_le a.2.2.2.2.1 a.2.2.2.2.2.1)
      (Nat.lt_of_le_of_lt (h.sh.mono (by
        have := h.sh.kind
        have := a.2.2.2.2.2.2.2
        have := h.kind.1
        omega) h.sh.len) a.2.2.2.2.2.2.1)
  have ne : trace X r x ≠ [] := by
    unfold trace
    cases x with
    | zero => omega
    | succ x => rw [chase,if_neg (by omega)];simp
  obtain ⟨z,e⟩ : ∃ z, (trace X r x).getLast?=some z := ⟨_,List.getLast?_eq_some_getLast ne⟩
  exact ⟨z,Nat.lt_of_le_of_lt (Nat.zero_le _) (chase_pos (List.mem_of_getLast? e)),e⟩

namespace Link
variable (s : Link) {B : Book}

def journal (B : Book) : Book :=
  List.replicate s.first.length [] ++ B.map (List.map s.addr)

theorem record_eq (h : Rows X) (a : Source r n) (m : x∈r.marks) :
    record (s.join X) (s.journal B) (s.ren r) (s.addr x) =
      (record X B r x).map s.addr := by
  obtain ⟨z,p,e⟩ := last_pos (X:=X) a m
  rw [record,record,s.trace_eq h ((a.window x m).data a.sh).1,List.getLast?_map,e,
    Option.map_some,Option.getD_some,Option.getD_some,s.pos p,journal,
    List.getElem?_append_right (by rw [List.length_replicate];omega),List.length_replicate,
    show s.first.length+z-1-s.first.length=z-1 by omega,List.getElem?_map]
  cases B[z-1]? <;> rfl

theorem freeze_eq (h : Rows X) (a : Source r n) :
    markCompletion (s.join X) (s.journal B) (s.ren r) =
      s.ren (markCompletion X B r) := by
  let f := record X B r
  let g := record (s.join X) (s.journal B) (s.ren r)
  have l : (r.marks.map s.addr).flatMap g=(r.marks.flatMap f).map s.addr := by
    rw [List.flatMap_map,List.map_flatMap]
    exact flat_same fun _ w => s.record_eq h a w
  have w : (r.marks.map s.addr).flatMap (rightRec g) =
      (r.marks.flatMap (rightRec f)).map s.addr := by
    rw [List.flatMap_map,List.map_flatMap]
    apply flat_same
    intro b mb
    have bpos := starPos (a.window b mb) a.sh
    have eq : g (s.addr b)=(f b).map s.addr := s.record_eq h a mb
    rw [rightRec,rightRec,eq,List.length_map,s.pos bpos,s.many (by omega),Nat.add_assoc]
  rw [markCompletion,markCompletion,s.marks,List.isEmpty_map]
  split
  · rfl
  change Line.mk (r.period+((r.marks.map s.addr).flatMap g).length)
    (ordered (r.pts.map s.addr++(r.marks.map s.addr).flatMap g++
      (r.marks.map s.addr).flatMap (rightRec g)))
    (ordered (r.marks.map s.addr++(r.marks.map s.addr).flatMap (rightRec g))) =
    pushLine s.addr ⟨r.period+(r.marks.flatMap f).length,ordered (unionPts r f),
      ordered (r.marks++r.marks.flatMap (rightRec f))⟩
  simp only [l,w,List.length_map,pushLine,s.sort,unionPts,List.map_append]

theorem gap_eq (h : Rows X) (p : 0<r.period) (l : 0<r.count) :
    gap (s.join X) (s.ren r) = (gap X r).map s.addr := by
  have f : r.count<r.pts.length := by unfold Line.count at *;omega
  have e : (s.ren r).pivot = s.addr r.pivot := by
    rw [Line.pivot,s.count,s.lookup _ (by omega)];rfl
  have d : (s.ren r).center = s.addr r.center := by
    rw [Line.center,s.count,s.lookup _ f];rfl
  simp only [gap,s.per,s.pts,List.length_map,e,d]
  split
  · rfl
  rw [s.inside_eq h _ (Nat.le_refl _) (s.up _),List.map_reverse]

theorem mark_gap (h : Rows X) (a : Source r n) :
    gap (s.join X) (s.ren (markCompletion X B r)) =
      (gap X (markCompletion X B r)).map s.addr := by
  have c := freeze a.sh X B
  apply s.gap_eq h
  · rw [c.per];have := a.sh.pos;omega
  rw [c.count a.sh];have := a.sh.posCount;omega

theorem family_eq (r : Line) (T : List Nat) (n : Nat) (pos : 0<n) :
    family (s.first.length+n) (s.ren r) (T.map s.addr) =
    (family n r T).map s.ren := by
  rw [family,family,List.isEmpty_map,List.length_map]
  split
  · rfl
  rw [List.map_map]
  apply List.map_inj_left.mpr
  intro i _
  have a : List.range' (s.first.length+n+1) i =
      (List.range' (n+1) i).map s.addr := by rw [s.many (by omega),Nat.add_assoc]
  have b : List.range' (s.first.length+n) i =
      (List.range' n i).map s.addr := (s.many pos i).symm
  simp only [Function.comp_apply,member,s.pts,s.marks,s.per,s.count,List.length_map,a,b]
  simp only [ren,pushLine,s.sort,List.map_append,List.map_drop,List.map_take,apply_ite (List.map s.addr)]

end Link
#print axioms Link.mark_gap
#print axioms Link.family_eq
end IBLP.Shift
