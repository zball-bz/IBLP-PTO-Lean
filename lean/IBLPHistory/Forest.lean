/-
Adapted from OneYTruth/ACA/GeoFinite.lean and GeoPR.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean.
The sum here repeats one IBLP start. Legal scripts are exactly the
finite operation histories, with no auxiliary proof state.
-/
import IBLPHistory.Edges

namespace GapStudy.History.Forest
open IBLP OneY.PairPTO OneY.PairPTO.KB OneY.PairPTO.ACA.Geo Encodable
def start (X : Diagram) (_ : ℕ) := X
def cmp (X : Diagram) := machine.lt (start X)

private theorem before_irrefl (p : List Nat) : ¬ Before p p := by
  induction p with
  | nil => exact id
  | cons a p ih => simp [Before,ih]

private theorem before_trans {p q r : List Nat} (a : Before p q) (b : Before q r) :
    Before p r := by
  induction p generalizing q r with
  | nil => contradiction
  | cons i p ih =>
    cases q with
    | nil => contradiction
    | cons j q =>
      cases r with
      | nil => exact trivial
      | cons k r =>
        rcases a with l | ⟨e,le⟩ <;> rcases b with t | ⟨d,te⟩
        · exact .inl (Nat.lt_trans l t)
        · exact .inl (l.trans_eq d)
        · exact .inl (e.trans_lt t)
        · exact .inr ⟨e.trans d,ih le te⟩

private theorem cancel (p q r : List Nat) :
    Before (p ++ q) (p ++ r) ↔ Before q r := by
  induction p with
  | nil => rfl
  | cons i p ih => simp [Before,ih]

noncomputable def width (s : Diagram) (x : Nat) := (machine.read (start s) x).1
noncomputable def path (s : Diagram) (x : Nat) := (machine.read (start s) x).2
noncomputable def root (s : Diagram) (n : Nat) := machine.write (start s) n (machine.root _)
noncomputable def digit (s : Diagram) (x : Nat) := (path s x).getD ((path s x).length - 1) 0

def Sub (s : Diagram) (p x : Nat) := width s p = width s x ∧ ∃ v, path s x = path s p ++ v
def Child (s : Diagram) (p x : Nat) := width s p = width s x ∧ ∃ i, path s x = path s p ++ [i]

variable {s : Diagram} {p x y q : Nat}

theorem valid (s : Diagram) (x : Nat) : machine.valid s (path s x) :=
  machine.legal_read (start s) x

theorem sub_root {n : Nat} : Sub s (root s n) x ↔ n = width s x := by
  simp [Sub,root,width,path,KB.Branching.root]

theorem child_digit (h : Child s p x) :
    path s x = path s p ++ [digit s x] := by
  obtain ⟨_,i,eq⟩ := h
  simp [digit,eq,List.getD_eq_getElem?_getD]

private theorem below (h : Child s p x) : cmp s x p := by
  refine .inr ⟨h.1.symm,?_⟩
  change Before (path s x) (path s p)
  rw [child_digit h]
  exact (cancel (path s p) [digit s x] []).mpr trivial |>
    fun b => by simpa using b

private theorem pick_child (e : width s p = width s x) {i v}
    (eq : path s x = path s p ++ i :: v) : ∃ q, Child s p q ∧ Sub s q x := by
  let l := path s p ++ [i]
  have h : machine.valid s l := by
    apply machine.valid_prefix (q := v)
    have a : l ++ v = path s x := by simp [l,eq]
    rw [a]
    exact valid s x
  let t := machine.write (start s) (width s p) ⟨l,h⟩
  have w : width s t = width s p := by simp [t,width]
  have b : path s t = l := by simp [t,path]
  exact ⟨t,⟨w.symm,i,b⟩,w.trans e,v,by simp [b,l,eq]⟩

private theorem split (h : Sub s p x) : x = p ∨ ∃ q, Child s p q ∧ Sub s q x := by
  obtain ⟨w,v,e⟩ := h
  cases v with
  | nil =>
    rw [List.append_nil] at e
    exact .inl (machine.read_injective (start s) (Prod.ext w.symm e))
  | cons i v => exact .inr (pick_child w e)

private theorem sibling (ch : Child s p q) (sy : Sub s p y)
    (lt : cmp s y q) :
    Sub s q y ∨ ∃ t, Child s p t ∧ digit s t < digit s q ∧ Sub s t y := by
  have w := ch.1.symm.trans sy.1
  have a : Before (path s y) (path s q) := (Or.resolve_left lt (not_lt_of_ge w.le)).2
  obtain ⟨e,v,vp⟩ := sy
  rw [vp,child_digit ch,cancel] at a
  cases v with
  | nil => contradiction
  | cons i v =>
    rcases a with l | ⟨eq,_⟩
    · obtain ⟨t,ht,b⟩ := pick_child e vp
      obtain ⟨u,hu⟩ := b.2
      rw [child_digit ht,vp,List.append_assoc] at hu
      have d : i = digit s t := (List.cons.inj (List.append_cancel_left hu)).1
      exact .inr ⟨_,ht,d.symm.trans_lt l,b⟩
    · exact .inl ⟨w,v,by simp [child_digit ch,vp,eq]⟩

noncomputable def tree (s : Diagram) : Tree Nat where
  root := root s
  sub := Sub s
  child := Child s
  digit := digit s
  lt := cmp s
  irrefl := fun i h => by
    rcases h with l | ⟨_,a⟩
    · exact (Nat.lt_irrefl _ l)
    · exact before_irrefl _ a
  trans := by
    intro i j k a b
    rcases a with l | ⟨e,p⟩ <;> rcases b with t | ⟨d,q⟩
    · exact .inl (Nat.lt_trans l t)
    · exact .inl (l.trans_eq d)
    · exact .inl (e.trans_lt t)
    · exact .inr ⟨e.trans d,before_trans p q⟩
  cover := fun i => ⟨_,sub_root.mpr rfl⟩
  roots := by
    intro n i h
    have u : width s (root s n) = n := by simp [width,root]
    rcases h with lt | ⟨e,_⟩
    · exact .inr ⟨_,lt.trans_eq u,sub_root.mpr rfl⟩
    · exact .inl (sub_root.mpr (e.trans u).symm)
  split := split
  before := below
  siblings := sibling

private theorem legal (s : Diagram) {A : Type} [Primcodable A] :
    PrimrecRel (fun _ : A => machine.legal (start s)) :=
  valid_pr.comp (Primrec.const s) (Primrec.snd.comp Primrec.snd)

theorem read_pr (s : Diagram) : Primrec (machine.read (start s)) :=
  KB.Code.primrec_unpack (legal s) Primrec.id

theorem width_pr (s : Diagram) : Primrec (width s) := Primrec.fst.comp (read_pr s)
theorem path_pr (s : Diagram) : Primrec (path s) := Primrec.snd.comp (read_pr s)

theorem root_pr (s : Diagram) : Primrec (root s) :=
  KB.Code.primrec_pack (legal s) (Primrec.id.pair (Primrec.const []))

theorem digit_pr (s : Diagram) : Primrec (digit s) :=
  (Primrec.list_getD 0).comp (path_pr s)
    (Primrec.nat_sub.comp (Primrec.list_length.comp (path_pr s)) (Primrec.const 1))

private theorem sub_check (p q : List Nat) :
    p = List.take p.length q ↔ ∃ v, q = p ++ v := by
  constructor
  · intro h
    exact ⟨q.drop p.length,(List.take_append_drop p.length q).symm.trans
      (congrArg (fun z => z ++ q.drop p.length) h.symm)⟩
  · rintro ⟨v,rfl⟩
    simp

theorem sub_pr (s : Diagram) : PrimrecRel (Sub s) := by
  have hp := (path_pr s).comp (Primrec.fst : Primrec (@Prod.fst Nat Nat))
  have hx := (path_pr s).comp (Primrec.snd : Primrec (@Prod.snd Nat Nat))
  exact ((Primrec.eq.comp ((width_pr s).comp Primrec.fst) ((width_pr s).comp Primrec.snd)).and
    ((Primrec.eq.comp hp (Primrec.list_take.comp (Primrec.list_length.comp hp) hx)).of_eq
      (fun _ => sub_check _ _)))

theorem child_pr (s : Diagram) : PrimrecRel (Child s) := by
  have hp := (path_pr s).comp (Primrec.fst : Primrec (@Prod.fst Nat Nat))
  have hx := (path_pr s).comp (Primrec.snd : Primrec (@Prod.snd Nat Nat))
  have hd := (digit_pr s).comp (Primrec.snd : Primrec (@Prod.snd Nat Nat))
  apply ((Primrec.eq.comp ((width_pr s).comp Primrec.fst) ((width_pr s).comp Primrec.snd)).and
    (Primrec.eq.comp hx (Primrec.list_append.comp hp
      (Primrec.list_cons.comp hd (Primrec.const []))))).of_eq
  exact fun z => ⟨fun h => ⟨h.1,_,h.2⟩,fun h => ⟨h.1,child_digit h⟩⟩


#print axioms tree
#print axioms child_pr
end GapStudy.History.Forest
