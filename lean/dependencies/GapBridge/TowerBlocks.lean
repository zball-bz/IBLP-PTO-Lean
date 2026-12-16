import GapBridge.TowerPredicate

/-! The argument on a single predicate rather than on a schema of
induction statements makes the height induction arithmetical. -/
namespace OmegaY.PTO.Gap.Tower
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second Raw Transfer Function
open Power
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop} {P : N → Prop}
  {B : RelN} {L Q H C J : ℕ} {f : N → N}

variable [Nonempty N] [IsWellOrder ℕ B]

theorem one_step (A : Raw W) (m : ModelOf numberTruth W D)
    (e : W C = fun x y => f x=y) (n : N)
    (cap : ∀ u x, (stepBoard A L Q H f n).Cap u x)
    {Y E : N → Prop} (d : D Y) (eq : Sentence.decode W E = W H)
    (v : Iter A P E Y)
    (prev : ∀ l, Board.OnOne (baseAt A L n) (row A Y l n)) (l : N) :
    Board.OnOne (baseAt A Q n) (row A Y l (A.S n)) := by
  let T := stepBoard A L Q H f n
  let X := row A Y l (A.S n)
  have a : row A Y (A.S l) n = T.Good X := by
    funext i
    apply propext
    rw [v.step]
    unfold action Board.Good
    apply forall_congr'
    intro x
    refine imp_congr_right (fun _ => exists_congr fun y => and_congr Iff.rfl ?_)
    exact (Sentence.decode_eq A E _ _).symm.trans
      ((congrFun (congrFun eq _) _).to_iff)
  exact T.transfer_one cap m.ti X (closed_cost A m e n (closed_row A m d l (A.S n)))
    (a ▸ prev (A.S l))

theorem all_blocks (hb : PrimrecRel B) (m : ModelOf numberTruth W D)
    (a : Valid W D iterate) (j : standard J=B) (base : Induct D (W J))
    (l : standard L=block B) (S : Raw W) (n : N) : Induct D (baseAt S L n) := by
  obtain ⟨A,_,_,su,pred⟩ := (Sentence.raw_of_truth m).raw
  have same := GOneCalc.pair_unique S A
  unfold baseAt
  rw [same]
  intro X d
  let tr := m.transfer X
  obtain ⟨Q,q⟩ := tr.pr (next_pr hb)
  obtain ⟨H,h⟩ := tr.pr (peaks_pr hb)
  obtain ⟨C,g,c,eq,_⟩ := tr.unary digitFn_pr
  obtain ⟨E,b,he⟩ := Sentence.defined_graph tr H
  have z := (real_iteration A).mp (a (fun _ => n) (fun _ => X) (fun _ => d))
  obtain ⟨Y,dy,v⟩ := z X d E (m.closed d b)
  have ind (s : N) : ∀ i, Board.OnOne (baseAt A L s) (row A Y i s) := by
    refine m.ti _ (m.closed dy (valid_def A L Y)) ?_ s
    intro r ih
    rcases pred r with a|⟨t,rfl⟩
    · rw [a,order_zero A tr l j]
      exact fun i => base _ (closed_row A m dy _ _)
    rw [order_succ A tr l q]
    exact one_step A m eq t (cap_transfer tr A l q h c eq t) dy he v
      (ih _ ((su t t).not_right.mpr (by
        have ir : ∀ x, ¬ W lessIndex x x := (tr.order standard_less).irrefl
        exact ir _)))
  have r : row A Y A.zero n = X := funext fun _ => propext (v.first _ _)
  have a₀ := ind n A.zero
  rw [r] at a₀
  exact a₀

#print axioms all_blocks
end OmegaY.PTO.Gap.Tower
