import Weak.Narrow

/-! Literal separation of the upper diagram used for the twelve-letter
word from the eighth and ninth rows. No value is assigned to a theory
without hypotheses. -/
namespace IBLP.Shift.Weak.Window
open WF030 IBLP.Shift.Bands

theorem ceiling_lt : R ceiling < R (X 1) := by
  rw [←sparse 0]
  have h : run op IBLP.B [2] ≠ [] := List.ne_nil_of_length_pos (by cbv)
  exact within [2] (2::List.replicate 9 0) h 3

theorem concrete :
    fromLimit 0 [2,2]=X 1 ∧ fromLimit 0 [2,3,0,0,0,0,0]=joint 1 ∧
    (joint 1).length=9 ∧ line (joint 1) 9=⟨3,[0,1,2,8,9],[]⟩ := by
  have h := address 1
  rw [←h]
  cbv

theorem order :
    R q < R thin ∧ R thin < R ceiling ∧ R ceiling < R (X 1) ∧
      R (X 1) < R (joint 1) ∧ R (joint 1)<R (X 2) :=
  ⟨q_to_thin,compare.2.1,ceiling_lt,rises_one 1⟩

def hasPrefix (α : Ordinal.{0}) (V : Diagram) (n : ℕ) :=
  ∃! T, Path IBLP.D T ∧ R T=α ∧ V <+: T ∧ n≤T.length

theorem eight (α : Ordinal.{0}) (lo : R (X 1)≤α) (hi : α < R IBLP.B) :
    hasPrefix α (X 1) 8 := by
  obtain ⟨T,t,_,v⟩ := strict_path Path.belowB hi
  rw [←sparse 0] at lo ⊢
  have a := nested_cut Path.belowB t (lo.trans v.ge) (v.trans_lt hi)
  exact ⟨T,⟨t,v,a,a.length_le⟩,fun Y w => TR.same_rank w.1 t (w.2.1.trans v.symm)⟩

theorem separation {w e₁ e₂ : Ordinal.{0}}
    (reported : w=OneY.PairPTO.rho OneY.Star.a)
    (physical : OneY.Weak.price OneY.Weak.Twin.ok ≤ R thin)
    (first_step : R (X 1)≤e₁) (second_step : R (joint 1)<e₂)
    (a : e₁<e₂) (b : e₂ < R IBLP.B) :
    w < R (X 1) ∧ w<e₁ ∧ hasPrefix e₁ (X 1) 8 ∧ hasPrefix e₂ (joint 1) 10 := by
  have l := (reported.trans_lt (OneY.Weak.Twin.small_rank.trans_le physical)).trans
    (compare.2.1.trans ceiling_lt)
  exact ⟨l,l.trans_le first_step,eight _ first_step (a.trans b),join_pin 1 _ second_step b⟩

theorem uniform {v r w : Ordinal.{0}} (lo : R (joint 0)<v) (a : v<r) (b : r<w)
    (hi : w < R IBLP.B) :
    hasPrefix v (joint 0) 6 ∧ hasPrefix r (joint 0) 6 ∧ hasPrefix w (joint 0) 6 :=
  ⟨join_pin 0 _ lo ((a.trans b).trans hi),join_pin 0 _ (lo.trans a) (b.trans hi),
    join_pin 0 _ ((lo.trans a).trans b) hi⟩

#print axioms concrete
#print axioms order
#print axioms separation
#print axioms uniform
end IBLP.Shift.Weak.Window
