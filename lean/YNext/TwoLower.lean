import YNext.Actual

/-! Unconditional lower comparison for 022 using the real expansion
tree of 1-Y(1,4). Neither the number of copied blocks, the height of a
lower layer nor the initial power index is bounded. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

namespace Actual
open OneY.Numeric (RootedRow BadAt rows layers active_parent_lower_root
  badAtTerminalContext badAt_height_and_top expandedMountain
  findBadRoot findBadRoot_sound expandValues)
variable {a : RootedRow} {h c : ℕ}


variable {s : ZeroY.Expr}

theorem prefix_profiles (s : ZeroY.Expr) (m : ℕ) :
    Agrees (ofWord s) (ofWord (Numeric.expand s m)) (s.values.length-1) := by
  have a := Numeric.layers_agree_below _ _ (YCompare.Flat.prefix_agree s m)
  exact ⟨fun _ l => ((a 0).height l).symm,
    fun j l t => ((a 0).rows t |>.2 j l).symm,
    fun j l t => ((a 1).rows t |>.2 j l).symm⟩

theorem drop (d : Full X (ofWord s) F h (x+1)) :
    Full X.dropLast (ofWord s) F h x ∧ X≠[] := by
  have last := d.lim (Nat.lt_succ_self x)
  have w : 0<(ofWord s).endAt h x := by unfold Profile.endAt Twin.stop H;omega
  have z := (d.col (Nat.lt_succ_self x)).pos w le_rfl
  refine ⟨d.crop (List.dropLast_prefix _) (Nat.le_succ _) (fun _ _ => le_rfl) ?_ ?_,
    List.ne_nil_of_length_pos (z.trans_le last)⟩
  · intro i b
    have e := (d.sep b (Nat.lt_succ_self _)).trans_le
      ((d.col (Nat.lt_succ_self _)).le (Nat.zero_le _) le_rfl)
    rw [List.length_dropLast];omega
  intro i j t _ p
  exact (lower_root (word s) (t:=t) p).2.le

theorem forward (h : ℕ) : YCompare.Forward (Reads h) := by
  rintro s X ⟨p,sh,cap,F,d⟩ ne m
  let x := s.val.values.length-1
  have n := List.length_pos_iff.mpr ne
  have l : s.val.values.length=x+1 := by unfold x;omega
  rw [l] at d
  have next : Shallow 2 (Numeric.expand s.val m) := Shallow.expand sh m
  cases e : findBadRoot s.val.values s.val.legal (s.val.values.length-1) with
  | none =>
    have len : (Numeric.expand s.val m).values.length=x := by
      change (expandValues _ _ m).length=_
      rw [Numeric.expandValues_of_no_parent _ _ _ ((Numeric.findBadRoot_none_iff _ _ _).mp e),
        List.length_take,Nat.min_eq_left (by omega)]
    obtain ⟨u,b⟩ := drop d
    have a := Numeric.layers_agree_below _ _ (YCompare.Flat.prefix_agree s.val m) 1
    refine ⟨X.dropLast,⟨p.trans (Path.ofPrefix (List.dropLast_prefix _)),next,?_,F,?_⟩,
      .single ⟨b,0,IBLP.zero X⟩⟩
    · intro j q
      change j<(Numeric.expand s.val m).values.length at q
      rw [len] at q
      exact (a.height q).trans_le (cap j (by omega))
    change Full X.dropLast _ _ _ (Numeric.expand s.val m).values.length
    rw [len]
    exact u.relabel (prefix_profiles s.val m)
      (fun _ _ t _ z => ((level (word s.val) 1).row t).parent_left z)
  | some z =>
    obtain ⟨k,t,y⟩ := z
    have w : k<2 := Shallow.bound sh (by omega) (findBadRoot_sound _ _ _ e).2
    obtain ⟨c,Y,G,a,v,t⟩ := live m l e w cap d p
    exact ⟨Y,⟨a,next,c,G,v⟩,t⟩

end Actual

open OneY.PairPTO (rho powerWord seedRank seedWord)
theorem finite_two (n : ℕ) :
    rho (powerWord 2 n) ≤ Shift.R (op (op IBLP.B 2) (n+4)) ∧
    Shift.R (op (op IBLP.B 2) (n+4)) < Shift.R (op IBLP.B 2) := by
  obtain ⟨X,p,h⟩ := initialized n
  have q := YCompare.read _ (Actual.forward n) h (sound030.ofPath h.1)
  have d := (sound030.ofPath Path.belowB).next 2
  have z := d.next (n+4)
  refine ⟨q.trans ?_,step_lt d ⟨?_,n+4,rfl⟩⟩
  · rcases pathCases p with a|a
    · exact (congrArg Shift.R a.symm).le
    exact (des_lt z a).le
  rw [←Start.actual];decide

theorem lower_two : seedRank 3 ≤ Shift.R (op IBLP.B 2) := by
  apply le_of_forall_lt
  intro α h
  obtain ⟨_,n,m⟩ := YCompare.source_step (s:=seedWord 3) h
  have v : α≤rho (powerWord 2 n) := m
  obtain ⟨g,k⟩ := finite_two n
  exact (v.trans g).trans_lt k

#print axioms Actual.forward
#print axioms finite_two
#print axioms lower_two
end YNext.Band
