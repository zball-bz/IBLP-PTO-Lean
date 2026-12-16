import ZThree.ArithLogic

/-! Terms defined by unique numerical graphs in every arithmetic
world. The language itself still has only binary relation symbols
and variable equality. -/
namespace GapStudy.ThreeSort.Local.Arith
open Function OneY.PairPTO.ACA
variable {Γ Δ Θ : Context} {x y z : Value Γ} {π : Pull Δ Γ}

def Term (Γ : Context) (x : Value Γ) :=
  ∀ ⦃Δ : Context⦄ ⦃π : Pull Δ Γ⦄, Carries Δ Γ π →
    ∀ ⦃y⦄, Mark Δ y → Def Δ (fun A w => x A (π A w)=y A w)

theorem Mark.term (h : Mark Γ x) : Term Γ x :=
  fun _ _ m _ k => Def.eq (m.mark h) k

theorem Term.comp (h : Term Γ x) (m : Carries Δ Γ π) :
    Term Δ (fun A w => x A (π A w)) := fun _ _ n _ k => h (m.trans n) k

theorem Term.use {R : ∀ A, Γ.args A → A.N → Prop} (h : Term Γ x)
    (p : ∀ {Δ : Context} (π : Pull Δ Γ), Carries Δ Γ π →
      ∀ y, Mark Δ y → Def Δ (fun A w => R A (π A w) (y A w))) :
    Def Γ (fun A w => R A w (x A w)) :=
  (ex (R:=fun A w y => x A w=y ∧ R A w y) fun _ m y k =>
    (h m k).and (p _ m y k)).congr fun _ _ => by simp

theorem Term.eq (h : Term Γ x) (k : Term Γ y) :
    Def Γ (fun A w => x A w=y A w) :=
  k.use (R:=fun A w v => x A w=v) fun _ m _ u => h m u

theorem Term.rel (h : Term Γ x) (k : Term Γ y) (i : ℕ) :
    Def Γ (fun A w => A.pred i (x A w) (y A w)) := by
  refine h.use (R:=fun A w v => A.pred i v (y A w)) ?_
  intro Δ π m v t
  exact (k.comp m).use (R:=fun A w z => A.pred i (v A w) z)
    fun _ n _ p => Def.rel _ (n.mark t) p

theorem Term.lt (h : Term Γ x) (k : Term Γ y) :
    Def Γ (fun A w => A.pred lessIndex (x A w) (y A w)) := h.rel k _

theorem Term.run (h : Term Γ x) (k : Term Γ y) (i : Nat.Partrec.Code) :
    Def Γ (fun A w => A.raw.run i (x A w) (y A w)) :=
  (h.rel k (Raw.runIndex i)).congr fun A _ => A.raw.graph _ _ _

theorem Term.numeral (n : ℕ) :
    Term Γ (fun A _ => OmegaY.PTO.Sentence.num A.raw n) := by
  intro Δ π m y h
  exact (h.term.run h.term (.const n)).congr fun A _ => by
    rw [←A.raw.graph,OmegaY.PTO.Sentence.graph_const A.raw n]

theorem Term.zero : Term Γ (fun A _ => A.raw.zero) := Term.numeral 0
theorem Term.one : Term Γ (fun A _ => A.raw.S A.raw.zero) := Term.numeral 1

theorem Term.succ (h : Term Γ x) : Term Γ (fun A w => A.raw.S (x A w)) := by
  intro Δ π m y k
  exact ((h.comp m).rel k.term Raw.succIndex).congr fun A _ =>
    (A.raw.succ_graph _ _).trans eq_comm

theorem Term.left (h : Term Γ x) : Term Γ (fun A w => A.raw.left (x A w)) := by
  intro Δ π m y k
  exact ((h.comp m).rel k.term Raw.fstIndex).congr fun A _ =>
    (A.raw.fst_graph _ _).trans eq_comm

theorem Term.right (h : Term Γ x) : Term Γ (fun A w => A.raw.right (x A w)) := by
  intro Δ π m y k
  exact ((h.comp m).rel k.term Raw.sndIndex).congr fun A _ =>
    (A.raw.snd_graph _ _).trans eq_comm

theorem Term.pair (h : Term Γ x) (k : Term Γ y) :
    Term Γ (fun A w => A.raw.pair (x A w) (y A w)) := by
  intro Δ π m z t
  have q := ((t.term.left.eq (h.comp m)).and (t.term.right.eq (k.comp m)))
  refine q.congr ?_
  intro A w
  constructor
  · rintro ⟨u,v⟩
    exact (congrArg₂ A.raw.pair u.symm v.symm).trans (A.raw.pair_unpair _)
  intro e
  dsimp only at e ⊢
  rw [←e,A.raw.left_pair,A.raw.right_pair]
  exact ⟨rfl,rfl⟩

#print axioms Term.numeral
#print axioms Term.pair
end GapStudy.ThreeSort.Local.Arith
