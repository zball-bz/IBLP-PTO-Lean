import IBLPShift.StarRepeat
import GapBridge.YFan

/-!
Two intrinsic characterizations of the proposed cuts. In each native
system the interval is exactly a prefix class. This does not identify
the order types of these two classes.
-/
namespace OneY.Star
open Numeric PairPTO Ordinal YCertificate

def earlier : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14,17,9],by simp [ZeroY.Legal]⟩
def neighbor : GeneratedExpr :=
  ⟨earlier,3,A_path.trans (YCertificate.lower _ _ rfl rfl (by decide) (by decide))⟩

theorem better : rho neighbor < rho a := by
  apply (typein_lt_typein GeneratedLt).mpr
  apply ZeroY.SeqLt.of_first_difference (s:=earlier.values) (t:=A.values)
    (c:=11) (by decide) (by decide) _ (by decide)
  intro i l
  rw [← List.getElem?_take_of_lt l, ← List.getElem?_take_of_lt (l:=A.values) l]
  rfl

theorem next_prefix {u v : ZeroY.Expr} (p : ExpansionPath u v)
    (h : earlier.values <+: u.values) : earlier.values <+: v.values ∨ ExpansionPath earlier v := by
  induction p with
  | refl => exact .inl h
  | @tail w _ n ih =>
    rcases ih with sub|d
    · by_cases eq : w = earlier
      · exact .inr (eq ▸ ExpansionPath.single w n)
      have size : earlier.values.length ≤ w.values.length-1 := by
        have l := sub.length_le
        have ne : ¬ w.values.length ≤ earlier.values.length :=
          fun k => eq (ZeroY.Expr.ext (sub.eq_of_length_le k).symm)
        omega
      have pre := List.prefix_take_iff.mpr (And.intro sub size)
      rw [← expandValues_take _ w.legal n] at pre
      exact .inl (List.prefix_take_iff.mp pre).1
    · exact .inr (.tail d n)

theorem path_prefix (t : GeneratedExpr) (h : earlier.values <+: t.val.values) :
    ExpansionPath t.val earlier := by
  have q := path_take t.val earlier.values.length
  rwa [show t.val.take earlier.values.length = earlier from
    ZeroY.Expr.ext (List.prefix_iff_eq_take.mp h).symm] at q

theorem cut (t : GeneratedExpr) :
    rho neighbor ≤ rho t ∧ rho t < rho a ↔ earlier.values <+: t.val.values := by
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨n,g⟩ := (cofinal a inc_a).1 (rho t) |>.mp h
    have first : earlier.values <+: (branch a (n+1)).val.values := by
      have pre : earlier.values <+: (branch a 1).val.values := by
        rw [split_a]
        exact List.prefix_iff_eq_take.mpr rfl
      have o : (branch a 1).val.values <+: (branch a (n+1)).val.values :=
        List.prefix_iff_eq_take.mpr (expandValues_nested_take A.values A.legal (by omega : 1 ≤ n+1)).symm
      exact pre.trans o
    have d := (rho_lt_iff t (branch a (n+1))).mp (g.trans (inc_a (Nat.lt_succ_self n)))
    rcases next_prefix (path_of_strictDescent d) first with goal|q
    · exact goal
    rcases q.eq_or_strictDescent with eq|down
    · rw [eq]
    exact (not_lt_of_ge l ((rho_lt_iff t neighbor).mpr down)).elim
  · intro pre
    refine ⟨rho_le_of_path neighbor t (path_prefix t pre),?_⟩
    obtain ⟨tail,g⟩ := pre
    apply (typein_lt_typein GeneratedLt).mpr
    change ZeroY.SeqLt t.val.values A.values
    rw [← g]
    apply ZeroY.SeqLt.of_first_difference (c:=11) (by simp [earlier]) (by decide) _ _
    · intro i l
      rw [List.getElem?_append_left (by change i<12;omega),
        ← List.getElem?_take_of_lt l,← List.getElem?_take_of_lt (l:=A.values) l]
      rfl
    · exact Nat.lt_succ_self 9

theorem larger (t : GeneratedExpr) (p : rho neighbor < rho t) (l : rho t < rho a) :
    12 < t.val.values.length := by
  have h := (cut t).mp ⟨p.le,l⟩
  by_contra! e
  have q : neighbor=t := Subtype.ext (ZeroY.Expr.ext (h.eq_of_length_le e))
  exact p.ne (congrArg rho q)

#print axioms cut
end OneY.Star

namespace IBLP.Shift.Star
open WF030
variable {X Y : Diagram}

theorem down (s : Path IBLP.D X) (h : Path X Y) : R Y ≤ R X := by
  rcases pathCases h with rfl | d
  · exact le_rfl
  exact (des_lt (sound030.ofPath s) d).le

theorem cut (t : Path IBLP.D X) :
    R row1515 ≤ R X ∧ R X < R Q ↔ row1515 <+: X := by
  have sub : Path IBLP.D row1515 := by rw [←reduce];exact below_run path [1]
  constructor
  · rintro ⟨l,h⟩
    have d := (sound030.comparable path t).resolve_right (fun r => h.not_ge (down t r))
    rcases unroll d with eq|⟨_,k,z⟩
    · exact (h.ne (congrArg R eq.symm)).elim
    have pref : row1515 <+: X ∨ Path row1515 X := by
      rw [←reduce]
      rcases Nat.lt_or_ge k 1 with e|e
      · exact .inr ((Path.ofPrefix ((sound030.ofPath path).nested e.le)).trans z)
      exact barrier z ((sound030.ofPath path).nested e)
    rcases pref with ans|p
    · exact ans
    rcases pathCases p with eq|e
    · rw [eq]
    exact (not_lt_of_ge l (des_lt (sound030.ofPath sub) e)).elim
  · intro pre
    refine ⟨down t (Path.ofPrefix pre),?_⟩
    rcases sound030.comparable path t with d|d
    · rcases pathCases d with eq|q
      · have g := pre.eq_of_length_le (by rw [← eq];decide)
        exact strict.1.ne (congrArg R (g.trans eq.symm)) |>.elim
      exact des_lt (sound030.ofPath path) q
    rcases barrier d pre with a|a
    · exact (strict.1.ne (congrArg R (a.eq_of_length_le (by decide)))).elim
    exact strict.1.not_ge (down sub a) |>.elim

theorem larger (t : Path IBLP.D X) (h : R row1515 < R X) (l : R X < R Q) :
    17 < X.length := by
  have sub := (cut t).mp ⟨h.le,l⟩
  by_contra! e
  exact h.ne (congrArg R (sub.eq_of_length_le e))

#print axioms cut
#print axioms larger
end IBLP.Shift.Star
