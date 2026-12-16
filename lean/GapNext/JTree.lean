/-
Adapted from Carry/Topic.lean and its cited sources in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here all initial prices are
strictly earlier positions. Each component uses the same fixed width.
-/
import GapNext.JState

namespace GapStudy.GapNext.SpineOrder.Transcript
open OneY.PairPTO OneY.PairPTO.Window.Relax OneY.PairPTO.Window.Relax.Serial
open KB ACA.Geo
def basis (m _ : ℕ) := SpineOrder.root m

theorem primrec_valid_at (s : ℕ) {α : Type} [Primcodable α]
    {n : α → ℕ} {p : α → List ℕ} (hp : Primrec p) :
    PrimrecPred (fun z => (branch 2).valid (basis s (n z)) (p z)) := by
  have run := primrec_evalB (Primrec.const 2) hp
    (Primrec.const (some (Scripts.pack 2 (SpineOrder.root s))))
  refine (Primrec.eq.comp (Primrec.option_isSome.comp run) (Primrec.const true)).of_eq ?_
  intro z
  rw [valid_iff]
  change (evalB 2 (p z) ((some (basis s (n z))).map (Scripts.pack 2))).isSome = true ↔ _
  simp only [evalB_pack, Option.isSome_map]

def compOrder (s : Nat) : Nat → Nat → Prop := (branch 2).lt (basis s)

theorem comp_pr (s : Nat) : PrimrecRel (compOrder s) := by
  apply (branch 2).primrec_lt (basis s)
  exact primrec_valid_at s (n:=Prod.fst) Primrec.snd

theorem gets (s n : ℕ) : Acc (rawStep 2) (basis s n) := by
  rw [show (2:ℕ)=1+1 from rfl,raw_eq]
  exact SpineOrder.acc s

theorem ordered (s : ℕ) : IsWellOrder ℕ (compOrder s) :=
  (branch 2).orderSum (basis s) (gets s)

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

noncomputable def width (s x : Nat) := ((branch 2).read (basis s) x).1
noncomputable def path (s x : Nat) := ((branch 2).read (basis s) x).2
noncomputable def root (s n : Nat) := (branch 2).write (basis s) n ((branch 2).root _)
noncomputable def digit (s x : Nat) := (path s x).getD ((path s x).length - 1) 0

def Sub (s p x : Nat) := width s p = width s x ∧ ∃ v, path s x = path s p ++ v
def Child (s p x : Nat) := width s p = width s x ∧ ∃ i, path s x = path s p ++ [i]

variable {s p x y q : Nat}

theorem valid (s x : Nat) : (branch 2).valid (basis s (width s x)) (path s x) :=
  (branch 2).legal_read (basis s) x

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
  have h : (branch 2).valid (basis s (width s p)) l := by
    apply (branch 2).valid_prefix (q := v)
    have a : l ++ v = path s x := by simp [l,eq]
    rw [e,a]
    exact valid s x
  let t := (branch 2).write (basis s) (width s p) ⟨l,h⟩
  have w : width s t = width s p := by simp [t,width]
  have b : path s t = l := by simp [t,path]
  exact ⟨t,⟨w.symm,i,b⟩,w.trans e,v,by simp [b,l,eq]⟩

private theorem split (h : Sub s p x) : x = p ∨ ∃ q, Child s p q ∧ Sub s q x := by
  obtain ⟨w,v,e⟩ := h
  cases v with
  | nil =>
    rw [List.append_nil] at e
    exact .inl ((branch 2).read_injective (basis s) (Prod.ext w.symm e))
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
end GapStudy.GapNext.SpineOrder.Transcript

