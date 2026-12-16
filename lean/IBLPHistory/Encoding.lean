import IBLPShift.Ranks
import OneYTruth.PairPTO.KBOrdinal

/-! Primitive-recursive presentation of the actual IBLP operations.
Use a literal triple for a line, the existing list encoding for diagrams,
and unrestricted input types. No validity assertion is needed for PR. -/
namespace GapStudy.History
open IBLP IBLP.WF030

def asTriple : Line ≃ ℕ × List ℕ × List ℕ where
  toFun a := (a.period, a.pts, a.marks)
  invFun a := ⟨a.1,a.2.1,a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance lineCode : Primcodable Line := Primcodable.ofEquiv _ asTriple

namespace PR
variable {A B : Type} [Primcodable A] [Primcodable B]

theorem triple : Primrec asTriple := Primrec.of_equiv (e:=asTriple)
theorem lineOf : Primrec asTriple.symm := Primrec.of_equiv_symm (e:=asTriple)
theorem period : Primrec Line.period := Primrec.fst.comp triple
theorem pts : Primrec Line.pts := Primrec.fst.comp (Primrec.snd.comp triple)
theorem marks : Primrec Line.marks := Primrec.snd.comp (Primrec.snd.comp triple)
theorem mk {f : A → ℕ} {g t : A → List ℕ} (a : Primrec f) (b : Primrec g) (c : Primrec t) :
    Primrec (fun x => Line.mk (f x) (g x) (t x)) := lineOf.comp (a.pair (b.pair c))

theorem last : Primrec (@List.getLast? B) :=
  (Primrec.list_head?.comp Primrec.list_reverse).of_eq
    fun _ => List.getLast?_eq_head?_reverse.symm

theorem init : Primrec (@List.dropLast B) :=
  (Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
    Primrec.id).of_eq fun _ => List.dropLast_eq_take.symm

theorem empty : Primrec (@List.isEmpty B) := by
  apply ((Primrec.eq.comp Primrec.list_length (Primrec.const 0)).decide).of_eq
  intro l
  cases l <;> rfl

theorem mem (l : A → List ℕ) (i : A → ℕ) (p : Primrec l) (q : Primrec i) :
    Primrec (fun x => (l x).contains (i x)) := by
  have z : PrimrecPred (fun x => i x ∈ l x) :=
    (Primrec.eq.exists_mem_list.comp p q).of_eq (fun _ => by simp)
  exact z.decide.of_eq (fun x => (List.contains_eq_mem _ _).symm)

theorem find {l : A → List ℕ} {p : A → ℕ → Bool}
    (a : Primrec l) (b : Primrec₂ p) : Primrec (fun x => (l x).find? (p x)) :=
  (Primrec.list_getElem?.comp a (Primrec.list_findIdx a b)).of_eq
    (fun _ => List.find?_eq_getElem?_findIdx.symm)

theorem filter {l : A → List B} {p : A → B → Bool}
    (a : Primrec l) (b : Primrec₂ p) : Primrec (fun x => (l x).filter (p x)) := by
  have d : Primrec₂ (fun x y => Option.guard (p x) y) := by
    apply Primrec₂.mk
    exact Primrec.ite (Primrec.eq.comp (show Primrec (fun t : A × B => p t.1 t.2) from b)
      (Primrec.const true)) (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact (Primrec.listFilterMap a d).of_eq (fun x =>
    congrFun (List.filterMap_eq_filter (p:=p x)) _)

theorem rangeFrom : Primrec₂ (fun a n => List.range' a n) := by
  apply Primrec₂.mk
  have z : Primrec₂ (fun (x : ℕ × ℕ) y => x.1 + y) :=
    Primrec₂.mk (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.snd) z).of_eq
    fun _ => List.range'_eq_map_range.symm

theorem replicate : Primrec₂ (fun n (x : B) => List.replicate n x) := by
  apply Primrec₂.mk
  have c : Primrec₂ (fun (x : ℕ × B) (_ : ℕ) => x.2) :=
    Primrec₂.mk (Primrec.snd.comp Primrec.fst)
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) c).of_eq
    fun _ => by simp only [List.map_const',List.length_range]

theorem insert : Primrec₂ (List.orderedInsert (· ≤ ·) : ℕ → List ℕ → List ℕ) := by
  let step := fun (x : ℕ × List ℕ) (p : ℕ × List ℕ × List ℕ) =>
    if x.1 ≤ p.1 then x.1 :: p.1 :: p.2.1 else p.1 :: p.2.2
  have sp : Primrec₂ step :=
    Primrec₂.mk (Primrec.ite
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  apply Primrec₂.mk
  apply (Primrec.list_rec Primrec.snd
    (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) sp).of_eq
  rintro ⟨a,l⟩
  change List.recOn l [a] (fun x y z => if a ≤ x then a::x::y else x::z) =
    List.orderedInsert (· ≤ ·) a l
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.orderedInsert_cons,←ih]

theorem ordered_pr : Primrec ordered := by
  have s : Primrec₂ (fun (_ : List ℕ) (x : ℕ × List ℕ) =>
      List.orderedInsert (· ≤ ·) x.1 x.2) :=
    Primrec₂.mk (insert.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_foldr Primrec.id (Primrec.const []) s).of_eq
  intro l
  change List.foldr (List.orderedInsert (· ≤ ·)) [] l =
    List.mergeSort l (fun a b => decide (a ≤ b))
  rw [List.mergeSort_eq_insertionSort]
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons,List.insertionSort_cons,ih]

#print axioms ordered_pr
end PR
end GapStudy.History
