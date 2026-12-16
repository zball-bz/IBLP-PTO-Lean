import IBLPHistory.Scan
import ThreeSort.Primitive

/-! The run tree uses just one natural number per expansion. All the
operations on rows have already been proved primitive recursive. Every
state is the actual diagram, not an ordinal surrogate. -/
namespace GapStudy.History
open IBLP IBLP.WF030 IBLP.Shift
open OneY.PairPTO.KB Ordinal Encodable
open ThreeSort.Arithmetic.Primitive

def machine : Branching Child where
  next := op
  enabled := fun X _ => X ≠ []
  steps := by
    intro Y X
    change Y ≠ [] ∧ (∃ n, X = op Y n) ↔ ∃ i, Y ≠ [] ∧ op Y i = X
    constructor
    · rintro ⟨p,i,e⟩
      exact ⟨i,p,e.symm⟩
    rintro ⟨i,p,e⟩
    exact ⟨p,i,e.symm⟩

abbrev RunState := Bool × Diagram

def go (s : RunState) (n : ℕ) : RunState :=
  (s.1 && !s.2.isEmpty, op s.2 n)

theorem go_pr : Primrec₂ go :=
  Primrec₂.mk ((Primrec.and.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.not.comp (PR.empty.comp (Primrec.snd.comp Primrec.fst)))).pair
      (PR.op_pr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

theorem go_spec (X : Diagram) (w : List ℕ) (b : Bool) :
    (w.foldl go (b,X)).1 = true ↔ b = true ∧ machine.valid X w := by
  induction w generalizing X b with
  | nil => simp
  | cons n w ih =>
    rw [List.foldl_cons]
    change (w.foldl go (b && !X.isEmpty,op X n)).1 = true ↔
      b = true ∧ X ≠ [] ∧ machine.valid (op X n) w
    rw [ih]
    simp [and_assoc]

theorem valid_pr : PrimrecRel machine.valid := by
  have h : Primrec (fun z : Diagram × List ℕ => z.2.foldl go (true,z.1)) :=
    Primrec.list_foldl (h:=fun _ p => go p.1 p.2) Primrec.snd
      ((Primrec.const true).pair Primrec.fst)
      (Primrec₂.mk (go_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.eq.comp (Primrec.fst.comp h) (Primrec.const true)).of_eq
    (fun z => (go_spec z.1 z.2 true).trans (and_iff_right rfl))

def word (x : ℕ) := (decode (α:=List ℕ) x).getD []

def domain (X : Diagram) (x : ℕ) := encode (word x) = x ∧ machine.valid X (word x)
def earlier (x y : ℕ) := Before (word x) (word y)

theorem word_pr : Primrec word := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
theorem domain_pr : PrimrecRel domain :=
  (Primrec.eq.comp ((Primrec.encode.comp word_pr).comp Primrec.snd) Primrec.snd).and
    (valid_pr.comp Primrec.fst (word_pr.comp Primrec.snd))
theorem earlier_pr : PrimrecRel earlier :=
  primrec_Before.comp (word_pr.comp Primrec.fst) (word_pr.comp Primrec.snd)

@[simp] theorem word_encode (w : List ℕ) : word (encode w)=w := by simp [word]

@[simp] theorem domain_encode (X : Diagram) (w : List ℕ) :
    domain X (encode w) ↔ machine.valid X w := by simp [domain]

abbrev Index (X : Diagram) := {x // domain X x}
def relation (X : Diagram) (x y : Index X) := earlier x.val y.val

def paths (X : Diagram) : relation X ≃r machine.before X where
  toFun x := ⟨word x.val,x.property.2⟩
  invFun w := ⟨encode w.val,(domain_encode X _).mpr w.property⟩
  left_inv x := Subtype.ext x.property.1
  right_inv _ := Subtype.ext (word_encode _)
  map_rel_iff' := Iff.rfl

theorem well {X : Diagram} (a : Acc Child X) : IsWellOrder (Index X) (relation X) where
  wf := (paths X).toRelEmbedding.wellFounded (machine.order a).wf
  trichotomous _ _ p q := (paths X).injective ((machine.order a).trichotomous _ _
    (mt (paths X).map_rel_iff.mp p) (mt (paths X).map_rel_iff.mp q))

theorem accessible {X : Diagram} (h : WellFounded (relation X)) : Acc Child X := by
  have step (i : Index X) : ∀ (Z : Diagram) (f : machine.Node Z → Index X),
      f (machine.root Z) = i →
      (∀ p q, machine.before Z p q → relation X (f p) (f q)) → Acc Child Z := by
    induction i using h.induction with
    | h i ih =>
      intro Z f e v
      constructor
      intro Y y
      obtain ⟨n,b,rfl⟩ := machine.steps.mp y
      have l := v _ _ (machine.push_lt_root b (machine.root _))
      rw [e] at l
      exact ih _ l _ (fun p => f (machine.push b p)) rfl
        (fun p q a => v _ _ (machine.push_lt_push b a))
  exact step _ X (paths X).symm rfl fun _ _ v => (paths X).symm.map_rel_iff.mpr v

theorem wo_iff (X : Diagram) : WellFounded (relation X) ↔ Acc Child X :=
  ⟨accessible,fun a => (well a).wf⟩

open scoped Ordinal
theorem bounds {X : Diagram} (s : Sound X) :
    letI := well s.acc
    R X < type (relation X) ∧ type (relation X) ≤ ω ^ R X + 1 := by
  letI := well s.acc
  letI := machine.order s.acc
  rw [(paths X).ordinalType_congr,rank_of s]
  exact ⟨(machine.bounds s.acc).1,machine.type_le s.acc⟩

noncomputable def dCode (X : Diagram) : Nat.Partrec.Code :=
  (decision_exists (L:=fun x _ => domain X x)
    (domain_pr.comp (Primrec.const X) Primrec.fst)).choose
noncomputable def rCode : Nat.Partrec.Code := (decision_exists earlier_pr).choose

noncomputable def program (X : Diagram) (s : Sound X) : Presented where
  domain := domain X
  relation := earlier
  domain_pr := domain_pr.comp (Primrec.const X) Primrec.id
  relation_pr := earlier_pr
  domain_code := dCode X
  relation_code := rCode
  domain_test := (decision_exists (L:=fun x _ => domain X x)
    (domain_pr.comp (Primrec.const X) Primrec.fst)).choose_spec
  relation_test := (decision_exists earlier_pr).choose_spec
  well := well s.acc

theorem calibrated (X : Diagram) (s : Sound X) :
    R X < (program X s).otp ∧ (program X s).otp ≤ ω ^ R X + 1 :=
  bounds s

theorem at_child (j u : ℕ) :
    R (op (Fragments.point j) u) <
      (program _ ((sound030.next (j+2)).next u)).otp :=
  (calibrated _ _).1

#print axioms valid_pr
#print axioms domain_pr
#print axioms earlier_pr
#print axioms wo_iff
#print axioms calibrated
#print axioms at_child
end GapStudy.History
