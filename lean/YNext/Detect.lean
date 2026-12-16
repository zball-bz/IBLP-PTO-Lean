import YNext.Horizon

/-! The binary test at a turn. The successor case checks its unique
output. The limit case compares with the guard at the active parent. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


variable {P Q : Panel} {F : Family P} {p : Tower.Deal}

namespace Family

def Covers (F : Family P) (X : Diagram) := ∃ n, Shift.R X≤Shift.R (F.run n).out

def single (e : ∀ n, (F.run n).out=(F.run 0).out) (u : Path D X) :
    Decidable (F.Covers X) :=
  match coversTest u (F.run 0).valid_out with
  | .isTrue h => .isTrue ⟨0,h⟩
  | .isFalse h => .isFalse (by rintro ⟨n,v⟩;rw [e] at v;exact h v)

def limit (a : Panels.Start p P Y) (u : Path D X) : Decidable (a.family.Covers X) :=
  match lessTest u a.data.valid with
  | .isTrue h => .isTrue (a.sup.mpr h)
  | .isFalse h => .isFalse (fun v => h (a.sup.mp v))

end Family

def Panel.detect (P : Panel) (ne : P.term.val.values≠[]) (u : Path D X) :
    Decidable ((P.next ne).Covers X) := by
  have c : P.Paid=none → Decidable ((P.next ne).Covers X) :=
    fun e => Family.single (P.fixed ne e) u
  unfold Panel.next at c ⊢
  split <;> rename_i e
  · split at c
    · exact c e
    · rename_i d; cases e.symm.trans d
  · exact Family.limit _ u

namespace Family
structure Turn (F : Family P) (X : Diagram) where
  n : ℕ
  bound : Shift.R X ≤ Shift.R (F.run n).out
  early : ∀ m, m<n → Shift.R (F.run m).out<Shift.R X

def find (F : Family P) (u : Path D X) (h : F.Covers X) : Turn F X := by
  letI : DecidablePred (fun n => Shift.R X≤Shift.R (F.run n).out) :=
    fun n => coversTest u (F.run n).valid_out
  unfold Covers at h
  exact ⟨Nat.find h,Nat.find_spec h,fun _ l => lt_of_not_ge (Nat.find_min h l)⟩

end Family
#print axioms Panel.detect
#print axioms Family.find
end YNext.Book
