import Recode.Presentation
import ZThree.LowArithmetic

/-! Transfer numerical induction by projecting each valid timed name to
its old numeral. The graph of the projection and the test for a valid
name are both numerical. -/
namespace GapStudy.Recode
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap ThreeSort ThreeSort.Arithmetic ThreeSort.Arithmetic.Primitive
open History Formula Function
variable {P : Presentation} {T : Presented} {M : ThreeSort.Model}

def projection (P : Presentation) (T : Presented) : Formula :=
  .imp (.rel Raw.fstIndex 0 2) (.imp (.rel Raw.fstIndex 1 3)
    (.imp (.rel T.declared.rel 0 1) (.rel (indexOf P.index) 2 3)))

theorem correct (e : T.relation = before P) : numberTruth (projection P T) := by
  have h : (projection P T).firstOrder := by simp [projection,imp,firstOrder]
  refine ⟨h,fun ρ => ?_⟩
  apply (forget_real _ h standard (fun _ => True) (fun _ => False) ρ (fun _ _ => False)).mp
  simp only [projection,real_imp,Real,Raw.standardModel.fst_graph,standard_order]
  intro x y t
  rw [x,y]
  rw [show standard T.declared.rel = T.relation from T.relation_test.exact,e] at t
  have v := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr t)
  rw [P.computes,Part.mem_some_iff] at v
  change P.lt (ρ 0).unpair.1 (ρ 1).unpair.1
  split at v
  · assumption
  contradiction

theorem projects (e : T.relation = before P) (t : TrueArithmetic M)
    (A : Raw M.pred) (m : Numeric M) (x y : M.N) :
    M.pred T.declared.rel x y → M.pred (indexOf P.index) (A.left x) (A.left y) := by
  obtain ⟨Y,b⟩ := m.existsSet
  let ρ : ℕ → M.N := fun
    | 0 => x
    | 1 => y
    | 2 => A.left x
    | _ => A.left y
  have l := t _ (correct e) ρ (fun _ => Y) (fun _ => b)
  simp only [projection,real_imp,Real,A.fst_graph,ρ] at l
  exact l trivial trivial

def projected (A : Raw M.pred) (T : Presented) (Y : M.N → Prop) (n : M.N) :=
  ∀ i, M.pred (indexOf T.domain_code) i i → A.left i=n → Y i

theorem projected_real (l : LowRealCA M) (T : Presented)
    (A : Raw M.pred) {Y : M.N → Prop} (s : Arithmetic.Reals M Y) :
    Arithmetic.Reals M (projected A T Y) := by
  let p := Formula.all 0 (.imp (.rel (indexOf T.domain_code) 0 0)
    (.imp (.rel Raw.fstIndex 0 1) (.mem 0 0)))
  have h := Inner.raw_image M l p 1 (fun _ => A.zero) (fun _ => Y) (fun _ => s)
  apply (show (fun n => p.Real M.pred (Arithmetic.Reals M)
    (update (fun _ => A.zero) 1 n) (fun _ => Y)) = projected A T Y from ?_) ▸ h
  funext n
  simp (disch:=decide) only [p,real_all,real_imp,Real,update_of_ne,update_self,A.fst_graph]
  exact propext (forall_congr' fun _ => imp_congr_right fun _ => imp_congr eq_comm Iff.rfl)

theorem transfer (m : Numeric M) (l : LowRealCA M) (t : TrueArithmetic M)
    (e : T.relation = before P) (h : Induct (Arithmetic.Reals M) (M.pred (indexOf P.index))) :
    Induct (Arithmetic.Reals M) (M.pred (indexOf (padded T).index)) := by
  letI := M.num
  obtain ⟨A,_⟩ := m.pa
  have a := (truth_model m t).transfer (fun _ => False)
  rw [read _ a]
  apply Declared.induction m
  intro Y s g i b
  apply h (projected A T Y) (projected_real l _ _ s) _ (A.left i) i b rfl
  intro n f j d q
  apply g j d
  intro k c r
  exact f (A.left k) (by rw [←q];exact projects e t A m k j r) k c rfl

theorem faster {q : Declared.Order} (m : Numeric M) (l : LowRealCA M) (t : TrueArithmetic M)
    (e : T.relation = before q.full) (h : WO M q) :
    Induct (Arithmetic.Reals M) (M.pred (indexOf (padded T).index)) := by
  letI := M.num
  apply transfer m l t e
  rw [q.agreement ((truth_model m t).transfer (fun _ => False))]
  exact Declared.induction m ((min_iff m q).mp h.2)

#print axioms faster
end GapStudy.Recode
