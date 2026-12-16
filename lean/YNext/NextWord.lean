import YNext.SeedPanel

/-! Lexicographic successors are obtained by appending a single one.
The key existence point is that this appended list is generated. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


theorem strict_prefix (a : s.val.values <+: t.val.values) (b : size s<size t) :
    rho s<rho t := (rho_prefix a).lt_of_ne (fun k => b.ne (congrArg size (rho_inj k)))

theorem rising {z : Numeric.RootAddress}
    (h : Numeric.findBadRoot t.val.values t.val.legal (size t-1)=some z) (n : ℕ) :
    rho (child t n)<rho (child t (n+1)) := by
  apply strict_prefix (nested t (Nat.le_succ _))
  have w := (Numeric.findBadRoot_sound _ _ _ h).2
  have v : z.column<t.val.values.length-1 :=
    (Numeric.rows (Numeric.layers (Numeric.rootedSequence t.val.values t.val.legal) z.layer).row
      z.row).forest.parent_left w.1
  change (Numeric.expandValues _ _ n).length<(Numeric.expandValues _ _ (n+1)).length
  rw [Numeric.expandValues_of_badRoot _ _ _ h,Numeric.expandValues_of_badRoot _ _ _ h,
    Numeric.reconstructedValues_length,Numeric.reconstructedValues_length,Nat.succ_mul]
  omega

theorem exists_succ (s : GeneratedExpr) : ∃ t, rho t=Order.succ (rho s) := by
  obtain ⟨d,b⟩ := (alpha_cofinal 0 _).mp (rho_lt_alpha s)
  obtain ⟨t,h,_⟩ := below_rho (s:=seedWord (d+1))
    ((Order.succ_le_iff.mpr b).trans_lt (seedRank_strict (show d+0<d+1 by omega)))
  exact ⟨t,h⟩

theorem succ_word (h : rho t=Order.succ (rho s)) :
    t.val.values=s.val.values++[1] := by
  have l : rho s<rho t := h.symm ▸ Order.lt_succ _
  obtain ⟨ne,m,u⟩ := YCompare.source_step l
  have k : rho (child t m)=rho s :=
    le_antisymm (Order.lt_succ_iff.mp ((YCompare.lower_child ne _).trans_eq h)) u
  have n : Numeric.findBadRoot t.val.values t.val.legal (size t-1)=none := by
    cases e : Numeric.findBadRoot t.val.values t.val.legal (size t-1) with
    | none => rfl
    | some z =>
      have q := rising e m
      rw [k] at q
      exact ((YCompare.lower_child ne _).not_ge (h.symm ▸ Order.succ_le_iff.mpr q)).elim
  have np := (Numeric.findBadRoot_none_iff _ _ _).mp n
  have a : t.val.values.dropLast=s.val.values := by
    have e := congrArg (fun y : GeneratedExpr => y.val.values) (rho_inj k)
    change Numeric.expandValues _ _ m=_ at e
    rwa [Numeric.expandValues_of_no_parent _ _ _ np,←List.dropLast_eq_take] at e
  have b : t.val.values.getLast ne=1 := by
    have z := Numeric.ofSequence_rootsOne _ t.val.legal _ np
    change t.val.values[t.val.values.length-1]?.getD 1=1 at z
    rw [List.getLast_eq_getElem]
    rwa [List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_iff.mpr ne) (by decide)),
       Option.getD_some] at z
  rw [←a,←b]
  exact (List.dropLast_append_getLast ne).symm

def raised (s : GeneratedExpr) : GeneratedExpr := by
  have e : ∃ t : GeneratedExpr, t.val.values=s.val.values++[1] := by
    obtain ⟨t,g⟩ := exists_succ s
    exact ⟨t,succ_word g⟩
  let v : ZeroY.Expr := ⟨s.val.values++[1],by
    obtain ⟨t,g⟩ := e;rw [←g];exact t.val.legal⟩
  exact ⟨v,by
    obtain ⟨t,g⟩ := e;rw [←(ZeroY.Expr.ext g : t.val=v)];exact t.property⟩

theorem raised_eq (s : GeneratedExpr) : rho (raised s)=Order.succ (rho s) := by
  obtain ⟨t,h⟩ := exists_succ s
  rw [←(values_ext (succ_word h) : t=raised s),h]

#print axioms raised
#print axioms raised_eq
end YNext.Book
