import IBLPShift.Ranks

/-! The two roots implement addition and left multiplication by powers
of omega. The statements require the actual joined input to be sound. -/
namespace IBLP.Shift
open WF030 Ordinal OneY.PairPTO
open scoped Ordinal
noncomputable section
variable {X Y : Diagram}

theorem nat_limit : (⨆ n : ℕ, ((n+2 : ℕ) : Ordinal.{0})) = ω := by
  apply le_antisymm
  · exact Ordinal.iSup_le_iff.mpr fun _ => (natCast_lt_omega0 _).le
  apply le_of_forall_lt
  intro x l
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  exact Ordinal.lt_iSup_iff.mpr ⟨n,Nat.cast_lt.mpr (by omega)⟩

namespace Link
variable (s : Link)

theorem has_more (n : X≠[]) : s.join X≠[] := by simp [join,n]

theorem pivot_join (h : Sound X) (n : X≠[]) :
    (active (s.join X)).pivot=s.addr (active X).pivot := by
  rw [s.active_eq n,s.pivot_eq (h.rows.top (List.length_pos_iff.mpr n))]

theorem add_rank (z : s.base=0) (h : Sound X) (d : Clean X) (t : Sound (s.join X)) :
    R (s.join X) = R s.first + R X := by
  induction h with
  | @check X rows idx ok next ih =>
    have h : Sound X := .check rows idx ok next
    by_cases n : X=[]
    · subst X;simp
    by_cases p : (active X).pivot=0
    · have q : (active (s.join X)).pivot=0 := by rw [s.pivot_join h n,p,s.zero,z]
      have m := t.next 0
      rw [IBLP.zero,s.drop n] at m
      have g : R (s.join X.dropLast)=R s.first+R X.dropLast :=
        ih n 0 (d.next h 0) m
      rw [succ_eq t (s.has_more n) q,succ_eq h n p,s.drop n,g,Order.succ_eq_add_one,
        Order.succ_eq_add_one,add_assoc]
    have ep : 0<(active X).pivot := by omega
    have eq : 0<(active (s.join X)).pivot := by
      rw [s.pivot_join h n];exact ep.trans_le (s.up _)
    have same (i : Nat) : R (op (s.join X) i)=R s.first + R (op X i) := by
      have e := t.next i
      rw [s.op_eq h d.kinds ep i] at e ⊢
      exact ih n i (d.next h _) e
    rw [expand_lim t eq,expand_lim h ep,(isNormal_add_right _).map_iSup bddAbove_of_small]
    exact iSup_congr fun n => same _

theorem rep_sound (u : s.base≤1) (g : Sound (extra s.first s.base))
    (h : Clean s.first) (n : Nat) : Sound (s.rep (n+1)) := by
  cases n with
  | zero =>
    rw [rep_next,show s.rep 0=[] by rfl,join_empty]
    exact g.prefix (List.prefix_append _ _)
  | succ n => rw [←s.full_extra u g h n];exact g.next _

theorem rep_add (z : s.base=0) (h : Clean s.first) (g : Sound (extra s.first s.base)) (n : Nat) :
    R (s.rep (n+1))=R s.first * ((n+1 : Nat) : Ordinal) := by
  have u : s.base≤1 := by omega
  induction n with
  | zero => simp [rep,repeatFrom]
  | succ n ih =>
    have ar := s.add_rank (X:=s.rep (n+1)) z (s.rep_sound u g h n) (s.rep_rows h _).2
      (s.rep_sound u g h (n+1))
    rw [s.rep_next (n+1),ar,ih,show ((n+1+1 : Nat) : Ordinal) =
        1+((n+1 : Nat) : Ordinal) by rw [Nat.add_comm (n+1) 1,Nat.cast_add,Nat.cast_one],
      mul_add,mul_one]

theorem times_omega (z : s.base=0) (ne : s.first≠[]) (h : Clean s.first)
    (g : Sound (extra s.first s.base)) :
    R (extra s.first s.base)=R s.first * ω := by
  have u : s.base≤1 := by omega
  have a : Sound s.first := g.prefix (List.prefix_append _ _)
  have eq : (⨆ n : ℕ, R (op (extra s.first s.base) (n+2))) =
      ⨆ n : ℕ, R s.first * ((n+2 : ℕ) : Ordinal) := by
    apply iSup_congr
    intro n
    rw [s.full_extra u g h]
    exact s.rep_add z h g (n+1)
  rw [expand_lim g (by simp),eq,
    ←(isNormal_mul_right (rank_pos a ne)).map_iSup bddAbove_of_small,nat_limit]

theorem append0 (h : Sound X) (k : Clean X) (n : X≠[]) (q : (active X).pivot=0)
    (b : s.base=1) :
    s.join X=extra (s.join X.dropLast) 0 := by
  have t : X=X.dropLast++[⟨1,[0,X.length],[]⟩] := by
    apply Eq.symm
    have f := last_line h k (List.length_pos_iff.mpr n) q
    have e := List.getLast?_eq_some_getLast n
    rw [active,e,Option.getD_some] at f
    obtain ⟨l,d⟩ := List.getLast?_eq_some_iff.mp e
    conv => lhs; arg 1; rw [d,List.dropLast_concat]
    rw [←f];exact d.symm
  conv => lhs; arg 2; rw [t]
  rw [s.join_app,extra,s.size,List.length_dropLast]
  have a : 0<X.length := List.length_pos_iff.mpr n
  simp only [List.map_cons,List.map_nil,ren,pushLine,zero,b,s.pos a,if_true]
  rw [show s.first.length+(X.length-1)+1=s.first.length+X.length by omega]

theorem lift_rank (b : s.base=1) (k : Clean s.first) (h : Sound X)
    (d : Clean X) (t : Sound (s.join X)) : R (s.join X)=R s.first * ω ^ R X := by
  have len : 0<s.first.length := by have:=s.bound;omega
  have p0 : 0<R s.first := rank_pos (t.prefix (List.prefix_append _ _))
    (List.ne_nil_of_length_pos len)
  induction h with
  | @check X rows idx ok next ih =>
    have h : Sound X := .check rows idx ok next
    by_cases n : X=[]
    · subst X;simp
    by_cases p : (active X).pivot=0
    · have y : Sound (s.join X.dropLast) := by
        rw [←s.drop n];exact t.prefix (List.dropLast_prefix _)
      have z : Clean X.dropLast := d.initial rows (List.dropLast_prefix _)
      let a : Link := ⟨s.join X.dropLast,0,Nat.zero_le _,y.rows⟩
      have step := s.append0 h d n p b
      rw [step] at t ⊢
      have u := a.times_omega rfl (List.ne_nil_of_length_pos (by
        change 0<(s.join X.dropLast).length;rw [size];omega))
        (s.join_clean k rows.dropLast z) t
      have v : R (s.join X.dropLast)=R s.first*ω ^ R X.dropLast := ih n 0 z y
      exact u.trans (by
        change R (s.join X.dropLast)*ω=R s.first*ω ^ R X
        rw [v,succ_eq h n p,opow_succ,mul_assoc])
    have ep : 0<(active X).pivot := by omega
    have eq : 0<(active (s.join X)).pivot := by
      rw [s.pivot_join h n];exact ep.trans_le (s.up _)
    have same (i : Nat) : R (op (s.join X) i)=R s.first * ω ^ R (op X i) := by
      have e := t.next i
      rw [s.op_eq h d.kinds ep i] at e ⊢
      exact ih n i (d.next h _) e
    rw [expand_lim t eq,expand_lim h ep,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
      (isNormal_mul_right p0).map_iSup bddAbove_of_small]
    exact iSup_congr fun _ => same _

end Link
end
#print axioms Link.add_rank
#print axioms Link.times_omega
#print axioms Link.lift_rank
end IBLP.Shift
