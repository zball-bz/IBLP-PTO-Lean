import GapBridge.Pool

/-! Bounded formulas defining the cumulative iteration histories. -/
namespace OmegaY.PTO.Gap.Thin.Tower
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct BoundedDef Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open _root_.OmegaY.PTO.Gap.Tower
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {A : Raw (Tests V)} {k : ℕ}

variable (A) (p e : U)
def rule (g : U) (l s x : Num V) :=
  (l=A.zero ∧ read V p x) ∨
  ∃ r, A.S r=l ∧ action A (read V e) s (row A (read V g) r (A.S s)) x

def ValidUntil (H : HeadData V) (g : U) (l : Num V) :=
  letI := numOrder H
  ∀ t, t<l → ∀ s x, row A (read V g) t s x ↔ rule A p e g t s x

def output (H : HeadData V) (g : U) (l z : Num V) :=
  letI := numOrder H
  A.left z<l ∧ read V g z ∨
  A.left z=l ∧ rule A p e g l (A.left (A.right z)) (A.right (A.right z))

def whole (H : HeadData V) (Z : U) (z : Num V) :=
  ∃ g, Mem V g Z ∧ ValidUntil A p e H g (A.S (A.left z)) ∧ read V g z

variable {A} (pair : PairGraph.Defines H A.pair)
    (h : letI := numOrder H; KeyDecode.Numbers A)
    {u : X → U} {l s x : X → Num V}

theorem member (a : Term Γ u) (b : Calc H Γ x) :
    Def V Γ (fun t => read V (u t) (x t)) :=
  Eval.useNum b (S:=fun t => read V (u t.1) t.2)
    (Def.mem (Term.snd _ nat) (a.fst nat))

include pair in
theorem row_small (a : Term Γ u) (t : Calc H Γ l) (v : Calc H Γ s) (b : Calc H Γ x) :
    Def V Γ (fun z => row A (read V (u z)) (l z) (s z) (x z)) :=
  member a (Eval.op pair t (Eval.op pair v b))

include pair h in
theorem action_small (a : Term Γ u) (t : Calc H Γ l) (v : Calc H Γ s) (b : Calc H Γ x) :
    Def V Γ (fun z => action A (read V e) (s z) (row A (read V (u z)) (l z) (A.S (s z))) (x z)) := by
  refine GOneRead.all_num H ?_
  intro Y Δ π m j y
  have yj := Eval.number H y
  refine (row_small pair (m.term a) (m.num t) (Eval.succNum h (m.num v)) yj).neg.imp
    (Def.existsNum H ?_)
  intro T Θ ρ n w i
  let r := m.trans n
  have wi := Eval.number H i
  exact (row_small pair (r.term a) (r.num t) (Eval.succNum h (r.num v)) wi).neg.and
    (member (Term.const e) (Eval.op pair (Eval.op pair (r.num v)
      (Eval.op pair (r.num b) wi)) (n.num yj)))

include pair h in
theorem rule_small (a : Term Γ u) (t : Calc H Γ l) (v : Calc H Γ s) (b : Calc H Γ x) :
    Def V Γ (fun z => rule A p e (u z) (l z) (s z) (x z)) := by
  refine ((Eval.num_eq t (Eval.constant H A.zero)).and (member (Term.const p) b)).or
    (Def.existsNum H ?_)
  intro Y Δ π m r g
  have d := Eval.number H g
  exact (Eval.num_eq (Eval.succNum h d) (m.num t)).and
    (action_small e pair h (m.term a) d (m.num v) (m.num b))

include pair h in
theorem valid_small (a : Term Γ u) (t : Calc H Γ l) :
    Def V Γ (fun z => ValidUntil A p e H (u z) (l z)) := by
  letI := numOrder H
  refine GOneRead.all_num H ?_
  intro Y Δ π m r g
  have d := Eval.number H g
  refine (Eval.num_lt d (m.num t)).imp (GOneRead.all_num H ?_)
  intro T Θ ρ n b i
  refine GOneRead.all_num H ?_
  intro W Λ σ w x j
  let f := n.trans w
  have p₀ := (m.trans f).term a
  have p₁ := f.num d
  have p₂ := w.num (Eval.number H i)
  have p₃ := Eval.number H j
  exact (row_small pair p₀ p₁ p₂ p₃).iff (rule_small p e pair h p₀ p₁ p₂ p₃)

include pair h in
theorem output_small : SmallOp H (output A p e H) := by
  letI := numOrder H
  intro X Γ u l z a b v
  obtain ⟨i,t⟩ := GOneRead.projections pair v
  obtain ⟨s,x⟩ := GOneRead.projections pair t
  exact ((Eval.num_lt i b).and (member a v)).or
    ((Eval.num_eq i b).and (rule_small p e pair h a b s x))

include pair h in
theorem whole_real (Z : U) : Reals V (whole A p e H Z) := by
  apply Def.reals _ H
  have u : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
  have d := Eval.succNum h (GOneRead.projections pair u).1
  refine PacketTower.exists_mem (Γ:={nat}) (P:=fun z => ValidUntil A p e H z.2 (A.S (A.left z.1)) ∧
    read V z.2 z.1) (Term.const Z) ?_
  exact (valid_small p e pair h (Term.snd _ id) (d.fst id)).and
    (member (H:=H) (Term.snd _ id) (u.fst id))

#print axioms output_small
#print axioms whole_real
end OmegaY.PTO.Gap.Thin.Tower
