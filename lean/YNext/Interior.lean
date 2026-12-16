import YNext.BarePort

/-! Build the progress set by pure separation in the *old* head.
We do not assume the external real witnessing a failed induction
belongs to that head. It will be dealt with by the rank argument. -/
namespace YNext.Inside
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Formula Function Levels Check Bare
open GapStudy GapStudy.History GapStudy.ThreeSort.Local
open IBLP
open scoped Classical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {P : Presentation}
variable {X : Diagram}

variable {B : Case n}


def reversed (p : BareRun.Binary) : BareRun.Binary where
  form w x y := p.form w y x
  eval v w x y := p.eval v w y x
  small _ _ _ := p.small _ _ _
  slots := by
    intro w x y i h
    rcases p.slots w y x i h with k|k|k <;> tauto
  read _ _ _ := p.read _ _ _

def cycle (V : ℕ→U→U→Prop) (ω E D : U) :=
  ∀ i, Mem V i D → Mem V i ω ∧ ∃ j, Mem V j D ∧ Graph.Entry V E j i

def blocked (V : ℕ→U→U→Prop) (ω E i : U) :=
  ∃ D, Mem V i D ∧ cycle V ω E D

def blockedFormula : Formula :=
  .ex 6 (.and (bel 0 6) (.all 7 (.imp (bel 7 6) (.and (bel 7 1)
    (.ex 8 (.and (bel 8 6) (Graph.entry 5 8 7)))))))

theorem blocked_matrix : Matrix false blockedFormula :=
  .exists' _ rfl (.both (.mem _ _) (Val.all_matrix _ (Val.imp_matrix (.mem _ _)
    (.both (.mem _ _) (.exists' _ rfl (.both (.mem _ _) (Pure.entry_matrix ..)))))))

theorem blocked_fresh : ¬blockedFormula.free false 2 := by
  have h := Pure.entry_slots 5 8 7 2
  simp only [blockedFormula,Formula.all,Formula.imp,bel,free,forall_const]
  grind only

theorem obtain_G (M : Head.Model V) (ω E : U) :
    ∃ G, ∀ i, Mem V i G ↔ Mem V i ω ∧ ¬blocked V ω E i := by
  obtain ⟨G,h⟩ := M.separate (.neg blockedFormula) (.neg blocked_matrix) blocked_fresh
    (update (fun _ => ω) 5 E) (fun _ _ => False)
  simp (disch := decide) only [blockedFormula,Formula.Real,real_all,real_imp,bel,Graph.entry_real,
    update_of_ne,update_self] at h
  exact ⟨G,h⟩

namespace Case

abbrev O (B : Case n) := Old B.V
abbrev rel (B : Case n) := part B.V
abbrev number (B : Case n) := OldInduction.old B.H
abbrev ω (B : Case n) := NatPlus.wObj B.H

structure Table (B : Case n) where
  E : B.O
  G : B.O
  step : ∀ i j : B.N, Graph.Entry B.rel E (B.number j) (B.number i) ↔ B.W stepIndex i j
  read : ∀ i, Mem B.rel i G ↔ Mem B.rel i B.ω ∧ ¬blocked B.rel B.ω E i

theorem table (B : Case n) : Nonempty (Table B) := by
  obtain ⟨E,h⟩ := TestGraphs.relation B.H.model (reversed (BareRun.formula stepIndex)) B.ω
  obtain ⟨G,w⟩ := obtain_G B.H.model B.ω E
  refine ⟨E,G,?_,w⟩
  intro i j
  rw [h,and_iff_right (NatPlus.mem B.H j),and_iff_right (NatPlus.mem B.H i)]
  exact B.names.ok _ _ _

namespace Table
variable (T : Table B)
def good (i : B.N) := Mem B.rel (B.number i) T.G

theorem numbers {i : B.O} (m : Mem B.rel i T.G) : Mem B.rel i B.ω := ((T.read i).mp m).1

theorem progresses (i : B.N) :
    T.good i ↔ ∀ j, B.W stepIndex i j → T.good j := by
  constructor
  · intro h j g
    refine (T.read _).mpr ⟨NatPlus.mem B.H j,?_⟩
    rintro ⟨Z,z,a⟩
    obtain ⟨W,p⟩ := HeadClock.NameCode.adjoin B.H Z (B.number i)
    apply ((T.read _).mp h).2
    refine ⟨W,(p _).mpr (.inr rfl),?_⟩
    intro x b
    rcases (p x).mp b with t|rfl
    · obtain ⟨u,d,m,e⟩ := a _ t
      exact ⟨u,d,(p _).mpr (.inl m),e⟩
    exact ⟨NatPlus.mem B.H i,_,(p _).mpr (.inl z),(T.step _ _).mpr g⟩
  intro h
  refine (T.read _).mpr ⟨NatPlus.mem B.H _,?_⟩
  rintro ⟨Z,z,a⟩
  obtain ⟨_,j,m,e⟩ := a _ z
  obtain ⟨w,rfl⟩ := NatPlus.numbers B.H j (a _ m).1
  exact ((T.read _).mp (h w ((T.step _ _).mp e))).2 ⟨Z,m,a⟩

theorem well : SetRank.Min B.rel T.G T.E := by
  intro Z z l
  by_contra! h
  obtain ⟨i,m⟩ := l
  apply ((T.read _).mp (z i m)).2
  refine ⟨Z,m,fun j p => ⟨T.numbers (z _ p),?_⟩⟩
  exact h j p

end Table
end Case
#print axioms Case.table
#print axioms Case.Table.progresses
#print axioms Case.Table.well
end
end YNext.Inside
