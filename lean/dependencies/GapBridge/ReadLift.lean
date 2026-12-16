import GapBridge.ReadOrder

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneReadLift.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParamRead
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode Enumeration BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open ParameterRows (Edges Prices Restricted Allowed)
open GOneRead (L lcode point labels labels_inj number_point def_L projections decode_l
  shift wide pad pad_point pad_mono pad_bound pad_start pad_shift to_code down_equation strict lower drop_code)
variable {k : ℕ} {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {H : HeadData V} {A : Raw (Tests V)} {T : Fin 1 → U}
  {R : Edges H k} {E : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic E} {N : Num V}
noncomputable section
theorem lift (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (rep : RowMatrix.Represents H A T R) (rows : Restricted H N A R)
    (hi : E < a H) (list : Lists H g.val e) {n c f β : Num V} {p : Prices H k}
    (cn : letI := numOrder H; c < n)
    (up : letI := numOrder H; ∀ i, i < n → γ H < labels A e f i)
    (inc : letI := numOrder H; ∀ i j, i < j → j < n → labels A e f i < labels A e f j)
    (lo : letI := numOrder H; ∀ i, i < n → labels A e f i < (e β).val)
    (edge : R p (labels A e f c) (e β).val) :
    letI := numOrder H
    let m := shift H (wide A N) n
    let v : Tuple m (Axis H) := fun i => pad A e N f i.val
    let d := table R (e β).val p v
    ∃ w, Holds (DiagramCode.language H A (k+2) 1) R d w (labels A e f c) ∧
      Freeze (labels A e f c) v w := by
  letI := numOrder H
  let m := shift H (wide A N) n
  let v : Tuple m (Axis H) := fun i => pad A e N f i.val
  let d := table R (e β).val p v
  have b := (e β).property.trans_lt hi
  have gb := (up c cn).trans (lo c cn)
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  obtain ⟨y,hy⟩ := to_code F h D hi list (pad_point D hi list N f)
    (pad_bound (gb.trans_le (e β).property) N f) m
  have same : (fun i : Ix m => labels A e y i.val) = v := funext fun i => hy i.val i.property
  have r : TupleCode.Coded H m v := same ▸ TupleCode.tuple D hi list m y
  have mono : StrictMono v := fun i j l => pad_mono h up inc N _ _ l j.property
  have lowerV : Low v (e β).val := by
    intro i
    change pad A e N f i.val < _
    by_cases s : i.val < wide A N
    · rcases ((h.lt_succ (A.S N) _).mp s).lt_or_eq with ll|eq
      · rw [pad,if_pos ll]
        exact (number_lt H _).trans gb
      rw [eq,pad_start h]
      exact gb
    have eq := down_equation (le_of_not_gt s : wide A N ≤ i.val)
    have t := (GOneRead.strict H (wide A N)).lt_iff_lt.mp (eq.trans_lt i.property)
    exact ((congrArg (pad A e N f) eq.symm).trans (pad_shift h N f _)).trans_lt (lo _ t)
  have input : Holds (DiagramCode.language H A (k+2) 1) R d v (e β).val :=
    ⟨r,mono,lowerV,fun _ _ _ _ w => w,fun _ _ _ w => w.2⟩
  exact ((rows _ b.le _ _).mp edge).2.2.2 m d (DiagramCode.close F h law mix rep m v r _ b p)
    v input (fun _ _ _ w => w.1)


/-- One template works on both tuples. The first digit is the fixed position
of the numerical band. Every other entry is a carried column or the top marker. -/
theorem together (h : letI := numOrder H; KeyDecode.Numbers A)
    {n m f u i p q : Num V} (mv : (readTable h R N e).Move n f u p q) :
    letI := numOrder H
    ∀ (v w : Tuple m (Axis H)) (j : ∀ t : Num V, t < n → Ix m),
      (∀ t l, v (j t l) = labels A e f t) → (∀ t l, w (j t l) = labels A e u t) →
      ∀ a, v a = number H i → w a = number H i →
      ∃ t : Form (k+2) m,
        InternalHull.Price (0 : Fin 1) (value t v) = price H i (unpack h e p) ∧
        InternalHull.Price (0 : Fin 1) (value t w) = price H i (unpack h e q) := by
  letI := numOrder H
  intro v w j vj wj a va wa
  let label := fun (V : Tuple m (Axis H)) (s : Option (Ix m)) =>
    match s with
    | none => (⊤ : WithTop (Axis H))
    | some z => ↑(V z)
  have choose_slot (l : Fin (k+1)) : ∃ s : Option (Ix m),
      label v s = unpack h e p l ∧ label w s = unpack h e q l := by
    let t := Sentence.num A l.val
    have d : (A.zero = Digit A p t ∧ A.zero = Digit A q t) ∨
        ∃ z, Tests V lessIndex z n ∧ A.S (Digit A f z) = Digit A p t ∧
          A.S (Digit A u z) = Digit A q t :=
      mv t ((h.agree _ _).mpr (h.numerals l.isLt))
    change ∃ s, label v s = h.coord e (Digit A p t) ∧ label w s = h.coord e (Digit A q t)
    rcases d with ⟨x,y⟩|⟨z,b,x,y⟩
    · rw [← x,← y,h.coord_zero]; exact ⟨none,rfl,rfl⟩
    rw [← x,← y,h.coord_succ,h.coord_succ]
    have lz := (h.agree _ _).mp b
    exact ⟨some (j z lz),congrArg WithTop.some (vj z lz),congrArg WithTop.some (wj z lz)⟩
  choose slots spec using choose_slot
  let t : Form (k+2) m := Fin.cons (some a) slots
  refine ⟨t,?_,?_⟩
  · apply congrArg (InternalHull.Price (0 : Fin 1))
    funext r
    cases r using Fin.cases with
    | zero => exact congrArg WithTop.some va
    | succ r =>
      have d := (spec r).1
      cases c : slots r <;> simpa only [label, c, value,t,Pi.toLex_apply,Fin.cons_succ,
        attach_succ] using d
  · apply congrArg (InternalHull.Price (0 : Fin 1))
    funext r
    cases r using Fin.cases with
    | zero => exact congrArg WithTop.some wa
    | succ r =>
      have d := (spec r).2
      cases c : slots r <;> simpa only [label,c,value,t,Pi.toLex_apply,Fin.cons_succ,
        attach_succ] using d

end
#print axioms together
#print axioms lift
end OmegaY.PTO.Gap.Thin.ParamRead
