import YCompare.Comparison

/-! Two short-circuits for the exact numerical expansion. Stop root
search at the first occupied layer. For reconstruction assemble only
the active layer and those below it, using the upstream recovery proof. -/
namespace YNext.Fast
open OneY OneY.Numeric
variable {s : List ℕ} {c n : ℕ}

def inLayer (a : RootedRow) (c k : ℕ) :=
  (List.range (height (layers a k).row c)).filterMap fun r => rowRoot a k r c

def first (a : RootedRow) (c : ℕ) : List ℕ → Option RootAddress
  | [] => none
  | k::ks => match inLayer a c k with
    | [] => first a c ks
    | z::_ => some z

theorem first_eq (a : RootedRow) (c : ℕ) (xs : List ℕ) :
    first a c xs=(xs.flatMap (inLayer a c)).head? := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    rw [first,List.flatMap_cons]
    cases inLayer a c k with
    | nil => exact ih
    | cons => rfl

def root (s : List ℕ) (hs : ZeroY.Legal s) (c : ℕ) :=
  if (ofSequence s).forest.parent c=none then none
  else first (rootedSequence s hs) c (List.range (sequenceBound s))

theorem root_eq : @Numeric.findBadRoot=@root := by
  funext s hs c
  rw [root]
  split
  · exact (findBadRoot_none_iff _ _ _).mpr (by assumption)
  rw [first_eq];rfl

theorem sound (s : List ℕ) (hs : ZeroY.Legal s) (c : ℕ) {z : RootAddress}
    (e : root s hs c=some z) : BadAt (rootedSequence s hs) z.layer z.row c z.column :=
  (findBadRoot_sound _ _ _ (by rw [root_eq];exact e)).2

def values (s : List ℕ) (hs : ZeroY.Legal s) (n : ℕ) : List ℕ :=
  let x := s.length-1
  if n=0 then s.take x else
  match e : root s hs x with
  | none => s.take x
  | some z =>
    (List.range (x+n*(x-z.column))).map
      (lowerTowerRooted (rootedSequence s hs) (sound _ _ _ e)).row.value

theorem values_eq (s : List ℕ) (hs : ZeroY.Legal s) (n : ℕ) :
    expandValues s hs n=values s hs n := by
  rw [values];split
  · rename_i e;rw [e,expandValues_zero]
  split
  · rename_i e
    apply expandValues_of_no_parent
    exact (findBadRoot_none_iff _ hs _).mp (by rw [root_eq];exact e)
  rename_i z e
  have q : findBadRoot s hs (s.length-1)=some z := by rw [root_eq];exact e
  rw [expandValues_of_badRoot _ _ _ q,reconstructedValues,assemble_expanded_sequence_lower]

def fastChild (s : GeneratedExpr) (n : ℕ) : GeneratedExpr :=
  let v : ZeroY.Expr := ⟨values s.val.values s.val.legal n,by
    rw [←values_eq];exact (expand s.val n).legal⟩
  ⟨v,by
    have e : (YCompare.child s n).val=v := ZeroY.Expr.ext (values_eq ..)
    rw [←e];exact (YCompare.child s n).property⟩

theorem child_eq : @YCompare.child=@fastChild := by
  funext s n
  exact Subtype.ext (ZeroY.Expr.ext (values_eq ..))

#print axioms root_eq
#print axioms child_eq
end YNext.Fast
