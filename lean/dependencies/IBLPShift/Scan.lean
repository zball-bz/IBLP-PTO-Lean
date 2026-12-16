import IBLPShift.Marks

/-! Commutation with the full scan, then all indices of a positive control. -/
namespace IBLP.Shift
open WF030
variable {X Y U : Diagram} {r : Line} {n t x y m : Nat} {b : Book}

theorem rows_prefix (l : Y <+: X) (h : Rows X) : Rows Y := by
  obtain ⟨u,rfl⟩ := l
  simpa only [List.take_left] using h.take Y.length

theorem reps (m n : Nat) (v : List Nat) :
    List.replicate (m+n) v=List.replicate m v++List.replicate n v := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem step_scan (n : Nat) (X : Diagram) (b : Book) (r : Line) (U : Diagram) :
    let a := markCompletion X b r
    let t := gap X a
    scan (n+1) X b (r::U) =
      scan n (X++family (X.length+1) a t) (b++(t::List.replicate t.length []))
        (remainder (X.length+1) t U) := rfl

theorem bare_of (h : Sound X) (p : 0<(active X).pivot) : Bare X X.length :=
  Complete.bare ⟨h,h.indexed⟩ (h.ready p)

theorem expand_op (h : 0<(active X).pivot) (n : Nat) :
    op X (n+2)=expand X (n+1) := by simp [op,Nat.ne_of_gt h]

theorem expand_sound (h : Sound X) (p : 0<(active X).pivot) (n : Nat) :
    Sound (expand X (n+1)) := by rw [← expand_op p n];exact h.next _

namespace Link
variable (s : Link)
theorem raise_eq (r : Line) (n a : Nat) :
    raiseAfter (s.first.length+n) a (s.ren r) = s.ren (raiseAfter n a r) := by
  have h (v : Nat) : (if s.first.length+n<s.addr v then s.addr v+a else s.addr v) =
      s.addr (if n<v then v+a else v) := by
    have := s.bound
    by_cases e : v=0
    · subst v;rw [s.zero,if_neg (by omega),if_neg (by omega),s.zero]
    rw [s.pos (by omega)]
    by_cases u : n<v
    · rw [if_pos (by omega),if_pos u,s.pos (by omega),Nat.add_assoc]
    rw [if_neg (by omega),if_neg u,s.pos (by omega)]
  simp only [ren,pushLine,raiseAfter,List.map_map]
  congr 1 <;> exact List.map_congr_left (fun i _ => h i)

theorem rem_eq (U : Diagram) (n : Nat) (T : List Nat) :
    remainder (s.first.length+n) (T.map s.addr) (U.map s.ren) =
      (remainder n T U).map s.ren := by
  simp only [remainder,List.isEmpty_map,List.length_map]
  split
  · rfl
  rw [List.map_map,List.map_map]
  exact List.map_congr_left (fun i _ => s.raise_eq i n T.length)

theorem journal_add (b : Book) (T : List Nat) :
    s.journal b ++ (T.map s.addr::List.replicate (T.map s.addr).length []) =
      s.journal (b++(T::List.replicate T.length [])) := by
  simp [journal]

theorem scan_eq (h : Suffix X.length U) (z : Rows (scan n X b U)) :
    scan n (s.join X) (s.journal b) (U.map s.ren) = s.join (scan n X b U) := by
  induction n generalizing X U b with
  | zero => rfl
  | succ n ih =>
    cases U with
    | nil => rfl
    | cons r U =>
      have w := rows_prefix (scanPrior X b (r::U) (n+1)) z
      let a := markCompletion X b r
      let t := gap X a
      rw [step_scan] at z
      rw [List.map_cons,step_scan,step_scan]
      rw [s.freeze_eq w h.hd,s.mark_gap w h.hd,s.size,Nat.add_assoc,
        s.family_eq _ _ _ (Nat.zero_lt_succ _),←s.join_app,s.journal_add,s.rem_eq]
      exact ih (h.step (r':=a) (T:=t)) z

theorem initial_journal (n : Nat) :
    List.replicate (s.first.length+n) [] = s.journal (List.replicate n []) := by
  simp [journal]

theorem source_eq (h : Bare X m) (n : Nat) :
    (copies (s.join X) n).dropLast.drop ((s.join X).length-1) =
    ((copies X n).dropLast.drop (X.length-1)).map s.ren := by
  have ne : copies X n ≠ [] :=
    List.ne_nil_of_length_pos (Nat.lt_trans (h.all n).pos (h.all n).room)
  rw [s.copies_eq h,s.drop ne,s.size,show s.first.length+X.length-1 =
    s.first.length+(X.length-1) by have := h.room;omega,join,
    List.drop_length_add_append,List.map_drop]

theorem expand_eq (h : Sound X) (w : Kinds X) (p : 0<(active X).pivot) (n : Nat) :
    expand (s.join X) (n+1) = s.join (expand X (n+1)) := by
  have l := (bare_of h p).room
  have ne := List.ne_nil_of_length_pos (Nat.lt_trans p l)
  rw [expand,s.source_eq (bare_of h p),List.length_map,s.drop ne,s.size,
    show s.first.length+X.length-1 = s.first.length+(X.length-1) by omega,s.initial_journal]
  exact s.scan_eq (originals h w p _) (expand_sound h p n).rows

theorem op_eq (h : Sound X) (w : Kinds X) (p : 0<(active X).pivot) (n : Nat) :
    op (s.join X) n = s.join (op X n) := by
  have a := bare_of h p
  have ne := List.ne_nil_of_length_pos (Nat.lt_trans p a.room)
  have pv : 0<(active (s.join X)).pivot := by
    rw [s.active_eq ne,s.pivot_eq a.ctrl]
    exact Nat.lt_of_lt_of_le p (s.up _)
  match n with
  | 0 => exact s.drop ne
  | 1 =>
    rw [op,op,if_neg (by omega),if_pos rfl,if_neg (by omega),if_pos rfl,
      s.expand_eq h w p 0,s.size,join,join,List.take_length_add_append,List.map_take]
  | k+2 =>
    rw [expand_op pv,expand_op p,s.expand_eq h w p]

end Link
#print axioms Link.scan_eq
#print axioms Link.op_eq
end IBLP.Shift
