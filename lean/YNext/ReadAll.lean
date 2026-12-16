import YNext.StepAll

/-! From an initial display of any finite depth, the full real 1-Y
word tree can be simulated. Capacity is fixed only on the last level. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

open OneY OneY.RootGeometry OneY.PairPTO.Native
variable {M N : Mountains} {F G J : Grid} {d : ℕ}

variable {h : ℕ} {s : ZeroY.Expr}

theorem retained (s : ZeroY.Expr) (m : ℕ) :
    Coincide (native s) (native (Numeric.expand s m)) (s.values.length-1) := by
  have a := Numeric.layers_agree_below _ _ (YCompare.Flat.prefix_agree s m)
  exact ⟨fun _ _ l => ((a _).height l).symm,fun _ t i l => ((a _).rows t |>.2 i l).symm⟩

theorem shrink (v : Good M d h (n+1)) (a : Full X M F d h (n+1)) :
    Full X.dropLast M F d h n ∧ X≠[] := by
  have last := a.lim (Nat.lt_succ_self n)
  have lt : 0<stop M d h n := tip_pos ..
  have z := (a.col (Nat.lt_succ_self n)).pos lt le_rfl
  refine ⟨a.crop v (List.dropLast_prefix _) (Nat.le_succ _) (fun _ _ => le_rfl) ?_,
    List.ne_nil_of_length_pos (z.trans_le last)⟩
  intro i b
  have e := (a.sep b (Nat.lt_succ_self _)).trans_le
    ((a.col (Nat.lt_succ_self _)).le (Nat.zero_le _) le_rfl)
  rw [List.length_dropLast];omega

theorem step_word (d h : ℕ) : YCompare.Forward (Reads d h) := by
  rintro s X ⟨p,sh,good,F,a⟩ ne m
  let x := s.val.values.length-1
  have n := List.length_pos_iff.mpr ne
  have l : s.val.values.length=x+1 := by unfold x;omega
  have next : Shallow (d+1) (Numeric.expand s.val m) := Shallow.expand sh m
  cases e : Numeric.findBadRoot s.val.values s.val.legal (s.val.values.length-1) with
  | none =>
    have len : (Numeric.expand s.val m).values.length=x := by
      change (Numeric.expandValues _ _ m).length=_
      rw [Numeric.expandValues_of_no_parent _ _ _ ((Numeric.findBadRoot_none_iff _ _ _).mp e),
        List.length_take,Nat.min_eq_left (by omega)]
    rw [l] at good a
    obtain ⟨u,b⟩ := shrink good a
    have f := retained s.val m
    refine ⟨X.dropLast,⟨p.trans (Path.ofPrefix (List.dropLast_prefix _)),next,?_,F,?_⟩,
      .single ⟨b,0,IBLP.zero X⟩⟩
    · change Good _ _ _ (Numeric.expand s.val m).values.length
      rw [len];exact f.law (good.short (Nat.le_succ _))
    change Full X.dropLast _ _ _ _ (Numeric.expand s.val m).values.length
    rw [len];exact f.draw u
  | some z =>
    obtain ⟨k,t,y⟩ := z
    have w : k<d+1 := Shallow.bound sh (by omega) (Numeric.findBadRoot_sound _ _ _ e).2
    let v : Deal := ⟨s.val,d,h,k,t,y,e,Nat.le_of_lt_succ w,good.bound⟩
    rw [l] at a
    obtain ⟨Y,G,u,f,z⟩ := v.advance a p m
    refine ⟨Y,⟨u,next,?_,G,f⟩,z⟩
    change Good (native (Numeric.expand v.word m)) _ _ (Numeric.expand v.word m).values.length
    rw [v.edge_len]
    exact (v.coincide m).law (v.next_good _)

theorem read_le {s : Numeric.GeneratedExpr} (a : Reads d h s X) :
    OneY.PairPTO.rho s≤Shift.R X :=
  YCompare.read _ (step_word _ _) a (sound030.ofPath a.1)

#print axioms step_word
#print axioms read_le
end YNext.Tower
