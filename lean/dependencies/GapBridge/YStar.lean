import GapBridge.YPath
import OneYTruth.PairPTO.ActualOrdinal

/-! The two stars live at different cuts of the standard generated 1-Y.
Both have an exact, strictly cofinal one-parameter sequence of triples. -/
namespace OneY.Star
open Numeric YCertificate PairPTO Ordinal
set_option maxRecDepth 4000

def A : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14,17,10],by simp [ZeroY.Legal]⟩
def B : ZeroY.Expr := ⟨[1,3,4,2,5,8,10],by simp [ZeroY.Legal]⟩
def C : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,6],by simp [ZeroY.Legal]⟩

theorem A_path : ExpansionPath (.seed 3) A :=
  ceiling_path.trans (YCertificate.lower _ _ rfl rfl (by decide) (by decide))

theorem B_path : ExpansionPath (.seed 3) B :=
  A_path.trans (path_take A 7)

theorem C_path : ExpansionPath (.seed 3) C := by
  have h0 : ExpansionPath (.seed 3) w_1_4 := .refl _
  have z0 := (ExpansionPath.tail h0 2)
  rw [step0] at z0
  have z1 := (z0.trans lower1).tail 1
  rw [step1] at z1
  have z2 := (z1.trans lower2).tail 1
  rw [step2] at z2
  have z3 := z2.tail 2
  rw [step3] at z3
  have z4 := z3.tail 1
  rw [step4] at z4
  exact (z4.trans trim4).trans (YCertificate.lower _ _ rfl rfl (by decide) (by decide))

def a : GeneratedExpr := ⟨A,3,A_path⟩
def b : GeneratedExpr := ⟨B,3,B_path⟩
def c : GeneratedExpr := ⟨C,3,C_path⟩

theorem positions :
    seedRank 2 < rho b ∧ rho b < rho a ∧ rho a < rho c ∧ rho c < seedRank 3 := by
  refine ⟨(typein_lt_typein GeneratedLt).mpr ?_,(typein_lt_typein GeneratedLt).mpr ?_,
    (typein_lt_typein GeneratedLt).mpr ?_,(typein_lt_typein GeneratedLt).mpr ?_⟩
  · exact ZeroY.SeqLt.take_lt (s:=B.values) (n:=2) (by decide)
  · exact ZeroY.SeqLt.take_lt (s:=A.values) (n:=7) (by decide)
  · apply ZeroY.SeqLt.of_first_difference (s:=A.values) (t:=C.values)
      (c:=7) (by decide) (by decide) _ (by decide)
    intro i hi
    rw [← List.getElem?_take_of_lt hi, ← List.getElem?_take_of_lt (l:=C.values) hi]
    rfl
  · apply ZeroY.SeqLt.of_first_difference (s:=C.values) (t:=w_1_4.values)
      (c:=1) (by decide) (by decide) _ (by decide)
    intro i hi
    have : i=0 := by omega
    subst i
    rfl

def branch (s : GeneratedExpr) (m : ℕ) : GeneratedExpr :=
  ⟨expand s.val m,by obtain ⟨n,p⟩ := s.property; exact ⟨n,.tail p m⟩⟩

def block (V : List Nat) : ℕ → List Nat
  | 0 => []
  | m+1 => block V m ++ V

theorem times {s : ZeroY.Expr} {x y : ℕ}
    (len : s.values.length - 1 = x) (h : BadAt (base s) 0 0 x y)
    (n : ℕ) :
    (expand s n).values = s.values.take x ++ block
      ((List.range (x-y)).map (fun i => s.values[y+i]?.getD 1)) n := by
  induction n with
  | zero =>
    change expandValues _ _ _ = _
    rw [expandValues_zero,len,block,List.append_nil]
  | succ n ih =>
    rw [units _ _ len h,Nat.succ_mul,← Nat.add_assoc,List.range_add,List.map_append,
      ← units s n len h,ih,block,← List.append_assoc]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have l := List.mem_range.mp hi
    dsimp only [Function.comp_apply]
    have old : orig x y (x + n * (x - y) + i) = y+i := by
      unfold orig
      rw [if_neg (by omega : ¬ x + n*(x-y) + i < y)]
      have e : x + n * (x-y) + i - y = i + (n+1)*(x-y) := by rw [Nat.succ_mul]; omega
      rw [e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt l]
    rw [old]

def U : List ℕ := [1,3,4,2,5,8,10,4]
def V : List ℕ := [9,14,17]
def U' : List ℕ := [1,3,4,2]
def V' : List ℕ := [5,8,10]

theorem split_a (n : ℕ) : (branch a n).val.values = (U ++ V) ++ block V n :=
  times (s:=A) (x:=11) (y:=8) rfl ⟨rfl,rfl⟩ n

theorem split_c (n : ℕ) : (branch c n).val.values = (U' ++ V') ++ block V' n :=
  times (s:=C) (x:=7) (y:=4) rfl ⟨rfl,rfl⟩ n

theorem grows (s : GeneratedExpr) {k j y : ℕ}
    (h : BadAt (base s.val) k j (s.val.values.length-1) y) :
    StrictMono (fun n => rho (branch s n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply (typein_lt_typein GeneratedLt).mpr
  have le : (expand s.val n).values.length < (expand s.val (n+1)).values.length := by
    rw [computed _ _ rfl h,computed _ _ rfl h,List.length_map,List.length_map,
      List.length_range,List.length_range,Nat.succ_mul]
    have l := (rows (layers (base s.val) k).row j).forest.parent_left h.1
    omega
  have lt := ZeroY.SeqLt.take_lt le
  change ZeroY.SeqLt (expand s.val n).values (expand s.val (n+1)).values
  have eq : (expand s.val (n+1)).values.take (expand s.val n).values.length =
       (expand s.val n).values := expandValues_nested_take _ _ (Nat.le_succ _)
  rwa [eq] at lt

/-- Cofinality in the actual global lexicographic well-order. -/
theorem cofinal (s : GeneratedExpr)
    (inc : StrictMono (fun n => rho (branch s n))) :
    (∀ o : Ordinal.{0}, o < rho s ↔ ∃ n, o < rho (branch s n)) ∧
    (⨆ n, rho (branch s n)) = rho s := by
  have h : ∀ o : Ordinal.{0}, o < rho s ↔ ∃ n, o < rho (branch s n) := by
    intro o
    constructor
    · intro l
      obtain ⟨t,e,p⟩ := below_rho l
      rcases (path_of_strictDescent p).eq_or_first_step with eq|⟨w,q,r⟩
      · exact (l.ne (e.symm.trans (congrArg rho (Subtype.ext eq)))).elim
      obtain ⟨_,n,rfl⟩ := step_iff_nonempty.mp q
      exact ⟨n+1,e.symm.trans_le (rho_le_of_path t (branch s n) r) |>.trans_lt (inc (Nat.lt_succ_self _))⟩
    · rintro ⟨n,l⟩
      exact l.trans_le (rho_le_of_path _ s (ExpansionPath.single s.val n))
  refine ⟨h,le_antisymm (Ordinal.iSup_le_iff.mpr ?_) (le_of_forall_lt ?_)⟩
  · intro n
    exact rho_le_of_path _ s (ExpansionPath.single s.val n)
  · intro o l
    obtain ⟨n,b⟩ := (h o).mp l
    exact b.trans_le (Ordinal.le_iSup (fun n => rho (branch s n)) n)

theorem inc_a : StrictMono (fun n => rho (branch a n)) :=
  grows a (k:=0) (j:=0) (y:=8) ⟨rfl,rfl⟩

theorem inc_c : StrictMono (fun n => rho (branch c n)) :=
  grows c (k:=0) (j:=0) (y:=4) ⟨rfl,rfl⟩

theorem star_sup : (⨆ n, rho (branch a n)) = rho a := (cofinal a inc_a).2
theorem other_sup : (⨆ n, rho (branch c n)) = rho c := (cofinal c inc_c).2

#print axioms positions
#print axioms split_a
#print axioms star_sup
end OneY.Star
