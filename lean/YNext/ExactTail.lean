import YNext.IntegerBands
import YNext.Complement

/-! An executable operation at every matched pair, and in
particular all its finite iterates above every integer point. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY.PairPTO
open OneY.Numeric (GeneratedExpr)

def bump (X : Diagram) : Diagram := X++[WF030.two 0 (X.length+1)]

theorem successor_below {α : Ordinal.{0}} (h : α<Shift.R IBLP.B) :
    Order.succ α<Shift.R IBLP.B := by
  obtain ⟨_,d,v⟩ := YCompare.cover_step (sound030.ofPath Path.belowB) h
  rw [fs,if_neg (by decide : (active IBLP.B).pivot≠0)] at v
  exact (Order.succ_le_iff.mpr (v.trans_lt (band_strict d))).trans_lt (Tower.strict_block (d+1))

theorem succ_form {X Y : Diagram} (p : Path D X) (q : Path D Y)
    (e : Shift.R Y=Order.succ (Shift.R X)) : Y=bump X := by
  have pos := (Order.lt_succ (Shift.R X)).trans_eq e.symm
  have ne : Y≠[] := fun t =>
    (show (0:Ordinal.{0})≤Shift.R X from bot_le).not_gt
      (pos.trans_eq ((congrArg Shift.R t).trans rank_empty))
  have h := sound030.ofPath q
  have z : (active Y).pivot=0 := by
    by_contra u
    have v := pos
    rw [expand_lim h (Nat.pos_of_ne_zero u),Ordinal.lt_iSup_iff] at v
    obtain ⟨n,l⟩ := v
    exact (step_lt h ⟨ne,n+2,rfl⟩).not_ge (e.trans_le (Order.succ_le_iff.mpr l))
  have m := (succ_eq h ne z).symm.trans e
  have w : Shift.R Y.dropLast=Shift.R X := by
    apply le_antisymm
    · exact Order.lt_succ_iff.mp ((Order.lt_succ _).trans_eq m)
    exact Order.lt_succ_iff.mp ((Order.lt_succ _).trans_eq m.symm)
  have v := YCompare.Flat.same (q.trans (Path.ofPrefix (List.dropLast_prefix Y))) p w
  have l := List.length_pos_iff.mpr ne
  have a : Y.getLast ne=WF030.two 0 Y.length := by
    have d := last_line h (clean q) l z
    rw [active,List.getLast?_eq_some_getLast ne] at d;exact d
  rw [bump,←v,List.length_dropLast,Nat.sub_add_cancel l,←a,List.dropLast_append_getLast]

theorem bump_correct {X : Diagram} (p : Path D X) (q : Shift.R X<Shift.R IBLP.B) :
    Path D (bump X) ∧ Shift.R (bump X)=Order.succ (Shift.R X) ∧
      Shift.R (bump X)<Shift.R IBLP.B := by
  obtain ⟨Y,h,_,e⟩ := strict_path Path.belowB (successor_below q)
  obtain rfl := succ_form p h e
  exact ⟨h,e,e.trans_lt (successor_below q)⟩

theorem tails {X : Diagram} {s : GeneratedExpr} (p : Path D X) (h : Shift.R X=rho s) (j : ℕ) :
    Path D (bump^[j] X) ∧ Shift.R (bump^[j] X)=rho (raised^[j] s) ∧
      (raised^[j] s).val.values=s.val.values++List.replicate j 1 := by
  induction j with
  | zero => exact ⟨p,h,by simp⟩
  | succ j ih =>
    obtain ⟨w,t,_⟩ := bump_correct ih.1 (ih.2.1.trans_lt ((rho_lt_alpha _).trans_eq two.symm))
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',raised_eq]
    refine ⟨w,t.trans (congrArg _ ih.2.1),?_⟩
    change _++[1]=_
    rw [ih.2.2,List.replicate_succ',List.append_assoc]

theorem blocks (d j : ℕ) :
    Path D (bump^[j] (Bands.X d)) ∧
    Shift.R (bump^[j] (Bands.X d))=rho (raised^[j] (seedWord (d+2))) ∧
    (raised^[j] (seedWord (d+2))).val.values=[1,d+3]++List.replicate j 1 :=
  tails (Bands.std d) (band_exact d) j

#print axioms bump_correct
#print axioms blocks
end YNext.Book
