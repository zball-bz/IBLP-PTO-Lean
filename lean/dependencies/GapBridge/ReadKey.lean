import GapBridge.RowsTables
import GapBridge.ParamSentence

/-! A numeric band becomes a fixed first digit in front of an arbitrary key.
The real codes use the head enumeration above the ordinal ω. -/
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


def attach (H : HeadData V) (i : Num V) (q : Key (k+1) (Axis H)) :
    Key (k+2) (Axis H) :=
  toLex (Fin.cons (↑(number H i) : WithTop (Axis H)) (fun j => q j))

@[simp] theorem attach_zero (i : Num V) (q : Key (k+1) (Axis H)) :
    attach H i q 0 = ↑(number H i) := rfl
@[simp] theorem attach_succ (i : Num V) (q : Key (k+1) (Axis H)) (j : Fin (k+1)) :
    attach H i q j.succ = q j := rfl

def price (H : HeadData V) (i : Num V) (q : Key (k+1) (Axis H)) : Prices H k :=
  InternalHull.Price 0 (attach H i q)

theorem price_lower {i j : Num V} {p q : Key (k+1) (Axis H)}
    (l : letI := numOrder H; i < j ∨ i = j ∧ p < q) :
    price H i p < price H j q := by
  refine Prod.Lex.lt_iff.mpr (.inr ⟨rfl,?_⟩)
  rcases l with a|⟨rfl,t,h,b⟩
  · exact ⟨0,fun x z => (Fin.not_lt_zero x z).elim,WithTop.coe_lt_coe.mpr a⟩
  refine ⟨t.succ,?_,b⟩
  intro x d
  cases x using Fin.cases with
  | zero => rfl
  | succ v => exact h v (Fin.succ_lt_succ_iff.mp d)

variable (h : letI := numOrder H; KeyDecode.Numbers A)

abbrev unpack (h : letI := numOrder H; KeyDecode.Numbers A) (e : Num V ≃ Set.Iic E)
    (q : Num V) : Key (k+1) (Axis H) := HullClosure.key h e q

def atom (h : letI := numOrder H; KeyDecode.Numbers A) (R : Edges H k)
    (N : Num V) (e : Num V ≃ Set.Iic E) (i q x y : Num V) : Prop :=
  letI := numOrder H
  i ≤ N ∧ γ H < (e x).val ∧ R (price H i (unpack h e q)) (e x).val (e y).val

theorem variable_key {i q : X → Num V} (D : PairGraph.Defines H (Digit A))
    (hi : E < a H) (list : Lists H g.val e) (t : Calc H Γ i) (u : Calc H Γ q) :
    KeyVar H Γ (fun w => attach (k:=k) H (i w) (unpack h e (q w))) := by
  letI := numOrder H
  constructor
  · intro w l
    cases l using Fin.cases with
    | zero =>
      intro z d
      obtain rfl := WithTop.coe_injective d
      exact (number_lt H _).trans (gamma_lt H)
    | succ j =>
      change RowMatrix.ValidDigit H (h.coord e (Digit A (q w) (Sentence.num A j.val)))
      rcases h.pred (Digit A (q w) (Sentence.num A j.val)) with a|⟨r,a⟩
      · rw [a,h.coord_zero]; exact fun _ b => (WithTop.coe_ne_top b.symm).elim
      rw [← a,h.coord_succ]
      exact fun _ b => WithTop.coe_injective b ▸ (e r).property.trans_lt hi
  intro l
  cases l using Fin.cases with
  | zero => exact number_point t
  | succ j =>
    exact Eval.coord h (u:=fun _ => E) (e:=fun _ => e) (g:=fun _ => g)
      (fun _ => hi) (fun _ => list) (Term.const _)
      (Eval.op D u (Eval.constant H (Sentence.num A j.val)))

theorem def_atom {i q x y : X → Num V} (D : PairGraph.Defines H (Digit A))
    (hi : E < a H) (list : Lists H g.val e) (rep : RowMatrix.Represents H A T R)
    (t : Calc H Γ i) (u : Calc H Γ q) (p : Calc H Γ x) (v : Calc H Γ y) :
    Def V Γ (fun w => atom h R N e (i w) (q w) (x w) (y w)) := by
  letI := numOrder H
  exact ((Eval.num_lt (Eval.constant H N) t).neg.congr (fun _ => not_lt)).and
    ((Eval.axis_lt (Eval.constAxis (γ H)) (point hi list p)).and
      (Def.edge rep 0 (variable_key h D hi list t u)
        (point hi list p) (point hi list v) (fun _ => (e _).property.trans_lt hi)))

def acode (h : letI := numOrder H; KeyDecode.Numbers A) (R : Edges H k) (N : Num V)
    (e : Num V ≃ Set.Iic E) (w : Num V) :=
  atom h R N e (A.left (A.left w)) (A.right (A.left w)) (A.left (A.right w)) (A.right (A.right w))

theorem codes (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (hi : E < a H) (list : Lists H g.val e) (rep : RowMatrix.Represents H A T R) (N : Num V) :
    Reals V (lcode A e) ∧ Reals V (acode h R N e) := by
  have t : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
  obtain ⟨u,w⟩ := projections P t
  obtain ⟨i,q⟩ := projections P u
  obtain ⟨x,y⟩ := projections P w
  exact ⟨(def_L hi list u w).reals H, (def_atom h (N := N) D hi list rep i q x y).reals H⟩

abbrev readTable (h : letI := numOrder H; KeyDecode.Numbers A) (R : Edges H k) (N : Num V)
    (e : Num V ≃ Set.Iic E) :=
  Param.reading A (k+1) N (lcode A e) (acode h R N e)

theorem decode_a (R : Edges H k) (N : Num V) (e : Num V ≃ Set.Iic E) (i q x y : Num V) :
    (readTable h R N e).R i q x y ↔ atom h R N e i q x y := by
  change Sentence.decode (Tests V) _ (A.pair i q) (A.pair x y) ↔ _
  rw [Sentence.decode_eq A]
  simp [acode,A.left_pair,A.right_pair]

end
#print axioms price_lower
#print axioms codes
#print axioms decode_a
end OmegaY.PTO.Gap.Thin.ParamRead
