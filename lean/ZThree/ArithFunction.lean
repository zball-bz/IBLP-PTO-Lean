import ZThree.ArithTerm

/-! Any total computable numerical function has a canonical action
in every arithmetic world. All first-order identities lift from the
ordinary natural numbers, including identities between different
implementations of the same computation.
-/
namespace GapStudy.ThreeSort.Local.Arith
open Function OneY.PairPTO.ACA
variable {Γ : Context} {x y : Value Γ}

abbrev Arrow := ∀ A : World, A.N → A.N
abbrev Binary := ∀ A : World, A.N → A.N → A.N
abbrev Relation := ∀ A : World, A.N → A.N → Prop

def DefArrow (F : Arrow) :=
  ∀ ⦃Γ : Context⦄ ⦃x⦄, Term Γ x → Term Γ (fun A w => F A (x A w))
def DefBinary (F : Binary) :=
  ∀ ⦃Γ : Context⦄ ⦃x y⦄, Term Γ x → Term Γ y → Term Γ (fun A w => F A (x A w) (y A w))
def DefRelation (F : Relation) :=
  ∀ ⦃Γ : Context⦄ ⦃x y⦄, Term Γ x → Term Γ y → Def Γ (fun A w => F A (x A w) (y A w))

theorem represented {f : ℕ → ℕ} (h : Computable f) :
    ∃ i, OneY.PairPTO.ACA.standard i=(fun x y => f x=y) :=
  standard_names (fun i j => f i=j) ((Primrec.eq (α:=ℕ)).computablePred.to_re.comp
    ((h.comp Computable.fst).pair Computable.snd))

structure FunctionName (f : ℕ → ℕ) where
  index : ℕ
  standard : OneY.PairPTO.ACA.standard index=(fun x y => f x=y)

namespace FunctionName
variable {f : ℕ → ℕ} (n : FunctionName f)

noncomputable section

def ofComputable (h : Computable f) : FunctionName f :=
  ⟨(represented h).choose,(represented h).choose_spec⟩

theorem total (A : World) : ∀ x, ∃ y, A.pred n.index x y := by
  apply transfer (P:=fun A => ∀ x, ∃ y, A.pred n.index x y)
  · refine all ?_
    intro Δ π m x h
    refine ex ?_
    intro Θ ρ k y t
    exact Def.rel _ (k.mark h) t
  change ∀ x, ∃ y, OneY.PairPTO.ACA.standard n.index x y
  rw [n.standard]
  exact fun _ => ⟨_,rfl⟩

theorem single (A : World) :
    ∀ x y z, A.pred n.index x y → A.pred n.index x z → y=z := by
  apply transfer (P:=fun A => ∀ x y z, A.pred n.index x y → A.pred n.index x z → y=z)
  · refine all ?_
    intro Δ π m x h
    refine all ?_
    intro Θ ρ k y t
    refine all ?_
    intro Ξ σ s z u
    have e := (k.trans s).mark h
    exact (Def.rel _ e (s.mark t)).imp ((Def.rel _ e u).imp (Def.eq (s.mark t) u))
  change ∀ x y z, OneY.PairPTO.ACA.standard n.index x y →
    OneY.PairPTO.ACA.standard n.index x z → y=z
  rw [n.standard]
  exact fun _ _ _ h k => h.symm.trans k

def run (A : World) (x : A.N) := (n.total A x).choose

theorem reads (A : World) (x y : A.N) :
    A.pred n.index x y ↔ n.run A x=y :=
  ⟨n.single A _ _ _ (n.total A x).choose_spec,
    fun z => z ▸ (n.total A x).choose_spec⟩

theorem defined : DefArrow n.run :=
  fun _ _ h _ _ m _ k => ((h.comp m).rel k.term _).congr fun _ _ => n.reads _ _ _

@[simp] theorem eval (x : ℕ) : n.run genuine x=f x := by
  refine (n.reads _ _ _).mp ?_
  change OneY.PairPTO.ACA.standard n.index x (f x)
  rw [n.standard]

end
end FunctionName

noncomputable section

def lift {f : ℕ → ℕ} (h : Computable f) : Arrow := (FunctionName.ofComputable h).run

theorem lift_def {f : ℕ → ℕ} (h : Computable f) : DefArrow (lift h) :=
  (FunctionName.ofComputable h).defined

@[simp] theorem eval_lift {f : ℕ → ℕ} (h : Computable f) (x : ℕ) : lift h genuine x=f x :=
  (FunctionName.ofComputable h).eval _

def lift₂ {f : ℕ → ℕ → ℕ} (h : Computable₂ f) : Binary :=
  fun A x y => lift (h.comp
    (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair))
      A (A.raw.pair x y)

theorem lift₂_def {f : ℕ → ℕ → ℕ} (h : Computable₂ f) : DefBinary (lift₂ h) :=
  fun _ _ _ x y => lift_def _ (x.pair y)

@[simp] theorem eval_lift₂ {f : ℕ → ℕ → ℕ} (h : Computable₂ f) (x y : ℕ) :
    lift₂ h genuine x y=f x y := by
  unfold lift₂
  rw [eval_lift]
  change f (Nat.unpair (Nat.pair x y)).1 (Nat.unpair (Nat.pair x y)).2=_
  rw [Nat.unpair_pair]

end
#print axioms eval_lift₂
#print axioms lift₂_def
end GapStudy.ThreeSort.Local.Arith
