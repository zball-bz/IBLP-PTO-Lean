import ZThree.ArithWorld

/-! First-order uniform definability with observable coordinates.
The same formula acts in the standard number model and the arithmetic
of any of the available three-sort models.
-/
namespace GapStudy.ThreeSort.Local.Arith
open Function

structure Context where
  args : World → Type
  keys : Type
  read : ∀ (A : World), args A → keys → A.N

abbrev Value (Γ : Context) := ∀ A, Γ.args A → A.N
abbrev Pred (Γ : Context) := ∀ A, Γ.args A → Prop
abbrev Pull (Δ Γ : Context) := ∀ A, Δ.args A → Γ.args A

def Mark (Γ : Context) (x : Value Γ) := ∃ i, ∀ A u, x A u=Γ.read A u i

def Def (Γ : Context) (P : Pred Γ) :=
  ∃ p : Expr Γ.keys, ∀ A u, p.eval A (Γ.read A u) ↔ P A u

def Carries (Δ Γ : Context) (π : Pull Δ Γ) :=
  ∀ i, Mark Δ (fun A u => Γ.read A (π A u) i)

def up (Γ : Context) : Context where
  args A := Γ.args A × A.N
  keys := Option Γ.keys
  read A x := adjoin (Γ.read A x.1) x.2

def empty : Context where
  args _ := Unit
  keys := Empty
  read _ _ := Empty.elim

variable {Γ Δ Θ : Context} {x y : Value Γ} {π : Pull Δ Γ} {ρ : Pull Θ Δ}
    {P Q : Pred Γ} {R : ∀ A, Γ.args A → A.N → Prop}

theorem Carries.refl (Γ : Context) : Carries Γ Γ (fun _ => id) :=
  fun i => ⟨i,fun _ _ => rfl⟩

theorem Carries.mark (m : Carries Δ Γ π) (h : Mark Γ x) :
    Mark Δ (fun A u => x A (π A u)) := by
  obtain ⟨i,k⟩ := h
  obtain ⟨j,t⟩ := m i
  exact ⟨j,fun A u => (k _ _).trans (t A u)⟩

theorem Carries.trans (h : Carries Δ Γ π) (k : Carries Θ Δ ρ) :
    Carries Θ Γ (fun A u => π A (ρ A u)) :=
  fun i => k.mark (h i)

theorem Carries.fst (Γ : Context) : Carries (up Γ) Γ (fun _ x => x.1) :=
  fun i => ⟨some i,fun _ _ => rfl⟩

theorem Mark.snd (Γ : Context) : Mark (up Γ) (fun _ x => x.2) :=
  ⟨none,fun _ _ => rfl⟩

theorem Def.eq (a : Mark Γ x) (b : Mark Γ y) :
    Def Γ (fun A w => x A w=y A w) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,l⟩ := b
  exact ⟨.eq i j,fun A w => by dsimp only;rw [h,l];rfl⟩

theorem Def.rel (t : ℕ) (a : Mark Γ x) (b : Mark Γ y) :
    Def Γ (fun A w => A.pred t (x A w) (y A w)) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,l⟩ := b
  exact ⟨.rel t i j,fun A w => by dsimp only;rw [h,l];rfl⟩

theorem Def.comp (p : Def Γ P) (m : Carries Δ Γ π) :
    Def Δ (fun A u => P A (π A u)) := by
  obtain ⟨φ,h⟩ := p
  unfold Carries Mark at m
  choose f e using m
  refine ⟨φ.rename f,fun A u => (φ.rename_eval _ _ _).trans ?_⟩
  rw [←show Γ.read A (π A u)=Δ.read A u ∘ f from funext fun i => e i A u]
  exact h _ _

theorem Def.congr (p : Def Γ P) (e : ∀ A u, P A u ↔ Q A u) : Def Γ Q :=
  (show P=Q from funext fun _ => funext fun _ => propext (e _ _)) ▸ p

theorem Def.neg (p : Def Γ P) : Def Γ (fun A w => ¬P A w) := by
  obtain ⟨φ,h⟩ := p
  exact ⟨.neg φ,fun A w => not_congr (h A w)⟩

theorem Def.and (p : Def Γ P) (q : Def Γ Q) :
    Def Γ (fun A w => P A w ∧ Q A w) := by
  obtain ⟨φ,h⟩ := p
  obtain ⟨ψ,g⟩ := q
  exact ⟨.and φ ψ,fun A w => and_congr (h A w) (g A w)⟩

theorem Def.or (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun A w => P A w ∨ Q A w) :=
  (p.neg.and q.neg).neg.congr fun _ _ => by tauto
theorem Def.imp (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun A w => P A w → Q A w) :=
  (p.and q.neg).neg.congr fun _ _ => by tauto
theorem Def.iff (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun A w => P A w ↔ Q A w) :=
  ((p.imp q).and (q.imp p)).congr fun _ _ => iff_iff_implies_and_implies.symm

theorem ex (p : ∀ {Δ : Context} (π : Pull Δ Γ), Carries Δ Γ π →
    ∀ y, Mark Δ y → Def Δ (fun A w => R A (π A w) (y A w))) :
    Def Γ (fun A w => ∃ y, R A w y) := by
  obtain ⟨φ,h⟩ := p _ (Carries.fst Γ) _ (Mark.snd Γ)
  exact ⟨.ex φ,fun A w => exists_congr fun y => h A (w,y)⟩

theorem all (p : ∀ {Δ : Context} (π : Pull Δ Γ), Carries Δ Γ π →
    ∀ y, Mark Δ y → Def Δ (fun A w => R A (π A w) (y A w))) :
    Def Γ (fun A w => ∀ y, R A w y) :=
  (ex (R:=fun A w y => ¬R A w y) fun _ m y h => (p _ m y h).neg).neg.congr
    fun _ _ => by simp

theorem transfer {P : World → Prop} (p : Def empty (fun A _ => P A))
    (u : P genuine) (A : World) : P A := by
  obtain ⟨φ,h⟩ := p
  exact (h A ()).mp (φ.transfer A ((h _ ()).mpr u))

#print axioms transfer
#print axioms all
end GapStudy.ThreeSort.Local.Arith
