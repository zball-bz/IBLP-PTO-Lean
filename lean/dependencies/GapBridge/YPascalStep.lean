import GapBridge.YPascalGeometry

/-! Exact lifting of non-successor expansions and of all generated paths.
When the last digit is 1, deletion suffices to lift the original move. -/
namespace OneY.Pascal
open Numeric YCertificate
variable {s t : ZeroY.Expr} {i k j x y n : Nat}

theorem up_prefix (s : ZeroY.Expr) (n : Nat) :
    up (s.take n) = (up s).take n := by
  apply ZeroY.Expr.ext
  change packed (s.take n) = (packed s).take n
  simp only [packed,ZeroY.Expr.take,List.length_take,← List.map_take,List.take_range]
  apply List.map_congr_left
  intro j hj
  have h := Nat.lt_min.mp (List.mem_range.mp hj)
  unfold face
  rw [if_pos (Nat.zero_le _),if_pos (Nat.zero_le _)]
  apply tri_eq
  intro r hr
  change (s.values.take n)[r]?.getD 1 = s.values[r]?.getD 1
  rw [List.getElem?_take_of_lt (by omega : r < n)]

theorem inj (e : up s = up t) : s = t := by
  have l : s.values.length = t.values.length := by rw [← length s,← length t,e]
  have f : base s = base t := by rw [← extract_up s,← extract_up t,e]
  apply ZeroY.Expr.ext
  apply List.ext_getElem l
  intro i hs ht
  have v : s.values[i]?.getD 1 = t.values[i]?.getD 1 :=
    congrArg (fun a => a.row.value i) f
  rwa [List.getElem?_eq_getElem hs,List.getElem?_eq_getElem ht] at v

theorem up_seed (n : Nat) : up (.seed n) = .seed (n+1) := by
  apply ZeroY.Expr.ext
  change [1,1+(n+1)] = [1,(n+1)+1]
  rw [Nat.add_comm 1]

theorem commute_aux (h : BadAt (base s) k j x y)
    (len : s.values.length-1 = x) (n : Nat) : expand (up s) n = up (expand s n) := by
  have l : x < s.values.length := by
    have p := (rows (layers (base s) k).row j).forest.parent_left h.1
    omega
  apply ZeroY.Expr.ext
  have em := computed s n len h
  have eq : (expand s n).values.length = x+n*(x-y) := by
    rw [em,List.length_map,List.length_range]
  rw [computed (up s) n (by rw [length,len]) (paid h)]
  change _ = (List.range (expand s n).values.length).map (face (val (expand s n) 0) 0)
  rw [eq]
  apply List.map_congr_left
  intro z hz
  rw [shifted_value h l]
  have b := List.mem_range.mp hz
  unfold face
  rw [if_pos (Nat.zero_le _),if_pos (Nat.zero_le _)]
  apply tri_eq
  intro r hr
  change _ = (expand s n).values[r]?.getD 1
  rw [em,List.getElem?_map, List.getElem?_range (by omega : r < x+n*(x-y))]
  rfl

theorem commute (gt : 1 < s.values[s.values.length-1]?.getD 1) (n : Nat) :
    expand (up s) n = up (expand s n) := by
  obtain ⟨k,j,p,h⟩ := exists_badAt (base s) (s.values.length-1) gt
  exact commute_aux h rfl n

theorem step_up (s : ZeroY.Expr) (n : Nat) :
    ExpansionPath (up s) (up (expand s n)) := by
  cases er : findBadRoot s.values s.legal (s.values.length-1) with
  | none =>
    have e : expand s n = s.take (s.values.length-1) := by
      apply ZeroY.Expr.ext
      exact expandValues_of_no_parent _ _ n ((findBadRoot_none_iff _ _ _).mp er)
    rw [e,up_prefix]
    exact path_take _ _
  | some a =>
    rw [← commute_aux (s:=s) (findBadRoot_sound _ _ _ er).2 rfl]
    exact .single _ _

theorem path_up (p : ExpansionPath s t) : ExpansionPath (up s) (up t) := by
  induction p with
  | refl => exact .refl _
  | tail _ n ih => exact ih.trans (step_up _ n)

theorem generated (s : ZeroY.Expr) (g : Generated s) : Generated (up s) := by
  obtain ⟨n,p⟩ := g
  exact ⟨n+1,by rw [← up_seed];exact path_up p⟩

def lift (s : GeneratedExpr) : GeneratedExpr := ⟨up s.val,generated _ s.property⟩

theorem strict (p : StrictDescent s t) : StrictDescent (up s) (up t) := by
  rcases (path_up (path_of_strictDescent p)).eq_or_strictDescent with eq|d
  · have dif : ZeroY.ExprLt s t := by
      clear eq
      induction p with
      | single h => exact exprLt_of_step h
      | tail _ h ih => exact ZeroY.exprLt_trans ih (exprLt_of_step h)
    have e := inj eq
    rw [e] at dif
    exact (ZeroY.exprLt_irrefl _ dif).elim
  · exact d

#print axioms commute
#print axioms path_up
#print axioms strict
end OneY.Pascal
