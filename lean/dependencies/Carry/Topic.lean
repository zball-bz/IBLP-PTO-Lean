/-
Adapted from ACA/GeoFinite.lean in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
A separate tree on the codes of unrestricted payments, with the actual branching relation.
-/
import Carry.SerialPR
import Carry.Equivalence
import OneYTruth.ACA.GeoFinite

namespace OneY.PairPTO.Window.Relax.Serial.Sort
open KB ACA.Geo
def compOrder (s : Nat) : Nat → Nat → Prop := (branch s).lt start

theorem comp_pr (s : Nat) : PrimrecRel (compOrder s) := by
  apply (branch s).primrec_lt start
  exact primrec_valid_comp (Primrec.const s) Primrec.fst Primrec.snd

theorem gets {s : Nat} (hs : 0<s) (n : ℕ) : Acc (rawStep s) (start n) := by
  cases s with
  | zero => omega
  | succ s => rw [raw_eq];exact acc s n

theorem ordered {s : Nat} (hs : 0<s) : IsWellOrder ℕ (compOrder s) :=
  (branch s).orderSum start (gets hs)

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

noncomputable def width (s x : Nat) := ((branch s).read start x).1
noncomputable def path (s x : Nat) := ((branch s).read start x).2
noncomputable def root (s n : Nat) := (branch s).write start n ((branch s).root _)
noncomputable def digit (s x : Nat) := (path s x).getD ((path s x).length - 1) 0

def Sub (s p x : Nat) := width s p = width s x ∧ ∃ v, path s x = path s p ++ v
def Child (s p x : Nat) := width s p = width s x ∧ ∃ i, path s x = path s p ++ [i]

variable {s p x y q : Nat}

theorem valid (s x : Nat) : (branch s).valid (start (width s x)) (path s x) :=
  (branch s).legal_read start x

theorem sub_root {n : Nat} : Sub s (root s n) x ↔ n = width s x := by
  simp [Sub,root,width,path,KB.Branching.root]

theorem child_digit (h : Child s p x) :
    path s x = path s p ++ [digit s x] := by
  obtain ⟨_,i,eq⟩ := h
  simp [digit,eq,List.getD_eq_getElem?_getD]

private theorem below (h : Child s p x) : compOrder s x p := by
  refine .inr ⟨h.1.symm,?_⟩
  change Before (path s x) (path s p)
  rw [child_digit h]
  exact (cancel (path s p) [digit s x] []).mpr trivial |>
    fun b => by simpa using b

private theorem pick_child (e : width s p = width s x) {i v}
    (eq : path s x = path s p ++ i :: v) : ∃ q, Child s p q ∧ Sub s q x := by
  let l := path s p ++ [i]
  have h : (branch s).valid (start (width s p)) l := by
    apply (branch s).valid_prefix (q := v)
    have a : l ++ v = path s x := by simp [l,eq]
    rw [e,a]
    exact valid s x
  let t := (branch s).write start (width s p) ⟨l,h⟩
  have w : width s t = width s p := by simp [t,width]
  have b : path s t = l := by simp [t,path]
  exact ⟨t,⟨w.symm,i,b⟩,w.trans e,v,by simp [b,l,eq]⟩

private theorem split (h : Sub s p x) : x = p ∨ ∃ q, Child s p q ∧ Sub s q x := by
  obtain ⟨w,v,e⟩ := h
  cases v with
  | nil =>
    rw [List.append_nil] at e
    exact .inl ((branch s).read_injective start (Prod.ext w.symm e))
  | cons i v => exact .inr (pick_child w e)

private theorem sibling (ch : Child s p q) (sy : Sub s p y)
    (lt : compOrder s y q) :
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

noncomputable def tree (s : Nat) : Tree Nat where
  root := root s
  sub := Sub s
  child := Child s
  digit := digit s
  lt := compOrder s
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
end OneY.PairPTO.Window.Relax.Serial.Sort
