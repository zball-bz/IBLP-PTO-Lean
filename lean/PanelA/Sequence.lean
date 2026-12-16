import PanelA.Arithmetic

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Numerically coded finite lists, including internally finite lists
whose lengths need not be standard. Endpoints are tested before reads. -/
open Encodable

abbrev nums (x : ℕ) := (decode (α:=List ℕ) x).getD []
@[simp] theorem read_nums (l : List ℕ) : nums (encode l)=l := by simp [nums]
theorem nums_rec : Primrec nums := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
theorem len_rec : Primrec (fun x => (nums x).length) := Primrec.list_length.comp nums_rec
theorem nth_rec : Primrec₂ (fun x (i : ℕ) => (nums x)[i]?.getD 0) :=
  Primrec₂.mk (Primrec.option_getD.comp (Primrec.list_getElem?.comp
    (nums_rec.comp Primrec.fst) Primrec.snd) (Primrec.const 0))
theorem cons_rec : Primrec₂ (fun x i => encode (i::nums x)) :=
  Primrec₂.mk (Primrec.encode.comp (Primrec.list_cons.comp Primrec.snd (nums_rec.comp Primrec.fst)))
theorem rest_rec : Primrec (fun x => encode (nums x).tail) :=
  Primrec.encode.comp (Primrec.list_tail.comp nums_rec)

abbrev len := lift len_rec.to_comp
abbrev nth := lift₂ nth_rec.to_comp
abbrev cons := lift₂ cons_rec.to_comp
abbrev rest := lift rest_rec.to_comp
abbrev nil (A : World) := number A (encode ([] : List ℕ))

theorem len_def : DefArrow len := lift_def _
theorem nth_def : DefBinary nth := lift₂_def _
theorem rest_def : DefArrow rest := lift_def _
theorem cons_def : DefBinary cons := lift₂_def _

@[simp] theorem len_std (x : ℕ) : len genuine x=(nums x).length := eval_lift _ _
@[simp] theorem nth_std (x i : ℕ) : nth genuine x i=(nums x)[i]?.getD 0 := eval_lift₂ _ _ _
@[simp] theorem cons_std (x i : ℕ) : cons genuine x i=encode (i::nums x) := eval_lift₂ _ _ _
@[simp] theorem rest_std (x : ℕ) : rest genuine x=encode (nums x).tail := eval_lift _ _

theorem nth_head (A : World) : ∀ x i, nth A (cons A x i) 0=i := by
  apply transfer (P:=fun A => ∀ x i, nth A (cons A x i) 0=i)
  · num_form
  intro x i
  rw [nth_std,cons_std,read_nums];rfl

theorem nth_cons (A : World) : ∀ x i j, nth A (cons A x i) (A.raw.S j)=nth A x j := by
  apply transfer (P:=fun A => ∀ x i j, nth A (cons A x i) (A.raw.S j)=nth A x j)
  · num_form
  intro x i j
  rw [nth_std,nth_std,cons_std,read_nums,succ_std]
  simp

theorem nth_tail (A : World) : ∀ x i, nth A (rest A x) i=nth A x (A.raw.S i) := by
  apply transfer (P:=fun A => ∀ x i, nth A (rest A x) i=nth A x (A.raw.S i))
  · num_form
  intro x i
  rw [nth_std,nth_std,rest_std,read_nums,succ_std]
  cases nums x <;> simp

theorem len_cons (A : World) : ∀ x i, len A (cons A x i)=A.raw.S (len A x) := by
  apply transfer (P:=fun A => ∀ x i, len A (cons A x i)=A.raw.S (len A x))
  · num_form
  intro x i
  rw [len_std,cons_std,read_nums,len_std,succ_std,List.length_cons]

theorem len_nil (A : World) : len A (nil A)=0 := by
  apply transfer (P:=fun A => len A (nil A)=0)
  · num_form
  rw [len_std,nil,number_std,read_nums];rfl

#print axioms nth_cons
#print axioms nth_tail

end
end GapStudy.ThreeSort.Local.Arith.Moves
