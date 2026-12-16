import IBLPShift.Rename

/-! Relabelling commutes with each genuine raw copy. The test on the
first low point is handled even if the lookup misses its argument. -/
namespace IBLP.Shift
open WF030
variable {X : Diagram} {r C : Line} {n m x v : Nat}

theorem rawMem {r : Line} (v : r∈X.drop n) :
    ∃ i, n < i ∧ i ≤ X.length ∧ line X i = r := by
  obtain ⟨j,h,e⟩ := List.mem_drop_iff_getElem.mp v
  refine ⟨n+j+1,by omega,by omega,?_⟩
  rw [line,Nat.add_sub_cancel,List.getElem?_eq_getElem (show n+j < X.length by omega),Option.getD_some,e]

theorem starPos (h : Interior r x) (a : Shape r n) : 0<x :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (h.data a).2.2.2.2.2.2.1

namespace Link
variable (s : Link)

theorem image_cases (a : Shape C n) (p : 0<C.pivot) (x : Nat) :
    (s.ren C).ap (s.first.length+n) (s.addr x)=s.addr (C.ap n x) ∨
      ((s.ren C).ap (s.first.length+n) (s.addr x)=0 ∧ C.ap n x=0 ∧ ¬CanSend C x) := by
  simp only [Line.ap,s.min_eq a,s.pivot_eq a,s.lt,s.le,s.pts,s.idx,s.per]
  split
  · exact .inl rfl
  rename_i e
  split
  · rename_i l
    left
    rw [s.pos (show 0<x by omega),s.pos p,s.pos (show 0<x+(n-C.pivot) by omega)]
    omega
  rename_i d
  by_cases w : C.pts.idxOf x+C.period<C.pts.length
  · exact .inl (s.lookup C w)
  right
  have l : C.pts.length ≤ C.pts.idxOf x+C.period := by omega
  have no : ¬CanSend C x := by
    intro can
    have lt := a.oldLoc (List.mem_of_mem_take (can (by omega) (by omega))) (by omega)
    unfold Line.count at lt
    omega
  exact ⟨by rw [Line.atN,s.pts,List.getElem?_eq_none (by rw [List.length_map];exact l)];rfl,
    by rw [Line.atN,List.getElem?_eq_none l];rfl,no⟩

theorem image (a : Shape C n) (p : 0<C.pivot) (g : CanSend C x) :
    (s.ren C).ap (s.first.length+n) (s.addr x)=s.addr (C.ap n x) :=
  (s.image_cases a p x).resolve_right (fun h => h.2.2 g)

theorem image_mark (a : Shape C n) (p : 0<C.pivot) (z : ∀ b∈C.marks, 0<b) (x : Nat) :
    (s.ren C).marks.contains ((s.ren C).ap (s.first.length+n) (s.addr x))
      = C.marks.contains (C.ap n x) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,List.contains_iff_mem,s.marks]
  rcases s.image_cases a p x with h|⟨e,d,_⟩
  · rw [h,s.mem]
  rw [e,d]
  refine iff_of_false ?_ fun t => Nat.lt_irrefl 0 (z _ t)
  intro a
  obtain ⟨u,l,j⟩ := List.mem_map.mp a
  have := z _ l
  have := s.up u
  omega

theorem keep (h : Bare X m) (lo : (active X).pivot≤v) (hi : v≤X.length)
    (b : Nat) (g : b∈(line X v).marks) :
    survives (s.join X) (s.ren (active X)) (s.ren (line X v)) (s.addr b) =
    survives X (active X) (line X v) b := by
  have a := h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi
  have d := ((h.ink _ lo hi).window _ g).data a
  have w := (h.ink X.length (Nat.le_of_lt h.room) (Nat.le_refl _)).window
  rw [activeLine] at w
  have z := fun b t => starPos (w b t) h.ctrl
  rw [survives,survives,s.trace_eq h.rows d.1,List.find?_map,s.pivot_eq h.ctrl]
  simp only [Function.comp_def,s.lt]
  cases e : (trace X (line X v) b).find? (fun x => decide (x < (active X).pivot)) with
  | none => rfl
  | some u =>
    have ap := s.image h.ctrl h.pos (h.dom lo hi d.2.2.2.1)
    simp only [Option.map_some,s.size,s.min_eq h.ctrl,s.lt,s.after_eq d.1 a,ap,s.le,
      s.image_mark h.ctrl h.pos z]

theorem transfer_eq (h : Bare X m) (lo : (active X).pivot≤v) (hi : v≤X.length) :
    transfer (s.join X) (s.ren (active X)) (s.ren (line X v)) =
    s.ren (transfer X (active X) (line X v)) := by
  let f := (s.ren (active X)).ap (s.first.length+X.length)
  have same (x : Nat) (a : x∈(line X v).pts) :
      f (s.addr x)=s.addr ((active X).ap X.length x) :=
    s.image h.ctrl h.pos (h.dom lo hi a)
  have mark : ((s.ren (line X v)).marks.filter
      (survives (s.join X) (s.ren (active X)) (s.ren (line X v)))) =
      ((line X v).marks.filter (survives X (active X) (line X v))).map s.addr := by
    rw [s.marks,List.filter_map,List.filter_congr (l:=(line X v).marks)
      (p:=survives (s.join X) (s.ren (active X)) (s.ren (line X v)) ∘ s.addr)
      (q:=survives X (active X) (line X v)) (s.keep h lo hi)]
  unfold transfer
  rw [mark,s.size,s.pts,List.map_map,List.map_map]
  change Line.mk (line X v).period _ _ = pushLine s.addr _
  unfold pushLine
  simp only [List.map_map]
  congr 1
  · exact List.map_inj_left.mpr same
  · refine List.map_inj_left.mpr (fun b g => same b ?_)
    have a := h.rows v (Nat.lt_of_lt_of_le h.pos lo) hi
    exact (((h.ink _ lo hi).window _ (List.mem_filter.mp g).1).data a).1

theorem copy_eq (h : Bare X m) : copy (s.join X) = s.join (copy X) := by
  have b := h.pos
  have ne : X≠[] := List.ne_nil_of_length_pos (Nat.lt_trans b h.room)
  rw [copy,copy,s.drop ne,s.active_eq ne,s.pivot_eq h.ctrl,s.pos b,
    show s.first.length+(active X).pivot-1=s.first.length+((active X).pivot-1) by omega,
    s.join_app,show s.join X=s.first++X.map s.ren from rfl,List.drop_length_add_append,←List.map_drop,List.map_map,List.map_map]
  apply congrArg (s.join X.dropLast ++ ·)
  apply List.map_inj_left.mpr
  intro r m
  obtain ⟨i,l,a,rfl⟩ := rawMem m
  exact s.transfer_eq h (by omega) a

theorem copies_eq (h : Bare X m) (i : Nat) : copies (s.join X) i = s.join (copies X i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [copies,copies,ih,s.copy_eq (h.all i)]

end Link
#print axioms Link.copies_eq
end IBLP.Shift
