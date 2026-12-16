import GapNext.IterateProved

/-! A strict separation for every integer block count. The program has domain all naturals and uses no minimization in the comparison. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling


theorem separates (k : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧
      proves (plus (k+2)) (Declared.ofFull P) ∧
      pto (loose k)<(Declared.ofFull P).otp := by
  cases k with
  | zero =>
    obtain ⟨P,a,_,b,_,_,_,l,_⟩ := Ceiling.strict_extension
    exact ⟨P,a,b,l⟩
  | succ n =>
    let T := standardCut n
    have u := T.auxiliary (k:=n+1) (reliable n) (fun C => Outer.rules C.toChain)
    obtain ⟨P,h,p,l⟩ := larger_in (A:=T.witness (reliable n)) (Γ:=plus (n+1+2))
      (fun _ e => .inl e) (fun _ g => plus_pure g) T.program_pr u
    exact ⟨P,h,p,((T.bound (reliable n)).trans_lt l).trans_le (Declared.full_le P)⟩

theorem strict_program (k : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧
      proves (minus (k+2)) (Declared.ofFull P) ∧ proves (plus (k+2)) (Declared.ofFull P) ∧
      proves (oneMore k) (Declared.ofFull P) ∧
      ¬proves (loose k) (Declared.ofFull P) ∧ ¬proves (segment k) (Declared.ofFull P) ∧
      pto (loose k)<(Declared.ofFull P).otp ∧
      (Declared.ofFull P).otp<seedRank (k+3) := by
  obtain ⟨P,a,p,l⟩ := separates k
  have q := (Bare.Reglue.programs (by omega : 0<k+2) (Declared.ofFull P)).mpr p
  have no : ¬proves (loose k) (Declared.ofFull P) := fun m => l.not_ge (otp_le m)
  exact ⟨P,a,q,p,(one_more k _).mpr p,no,mt (exact_segment k _).mp no,l,
    global_strict (by omega : 0<k+2) p⟩

theorem strict (k : ℕ) : pto (loose k)<seedRank (k+3) := by
  obtain ⟨_,_,_,_,_,_,_,l,u⟩ := strict_program k
  exact l.trans u

theorem strict_cut (k : ℕ) : pto (segment k)<seedRank (k+3) :=
  (segment_eq k).trans_lt (strict k)

theorem strict_all (k : ℕ) :
    pto (loose k)<pto (minus (k+2)) ∧
    pto (loose k)<pto (plus (k+2)) ∧
    pto (loose k)<pto (oneMore k) := by
  obtain ⟨a,b⟩ := integer_points (by omega : 0<k+2)
  exact ⟨(strict k).trans_eq a.symm,(strict k).trans_eq b.symm,
    (strict k).trans_eq (collect_seed _).2.symm⟩

theorem growing : StrictMono (fun k => pto (loose k)) :=
  strictMono_nat_of_lt_succ (fun k => (strict k).trans_le (open_bounds (k+1)).1)

#print axioms strict_program
#print axioms strict
#print axioms strict_all
#print axioms growing
end GapStudy.GapNext.Iterate
