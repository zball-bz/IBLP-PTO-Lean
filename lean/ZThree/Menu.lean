import ZThree.Clause

/-! Instantiate the general stage recursion. There are no high
quantifiers hidden in the instruction and no premise that any
particular initial segment is externally well founded. -/
namespace GapStudy.ThreeSort.Local.Program
open Function Production Ledger
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {S : View M}
    {X : Type} {Γ : Ctx M X} {K : X → View M} {p : List Clause} {x y z : M.R}
    {i j : M.N}

noncomputable section

def label (B : Alphabet M) (i : M.N) (x y : M.R) := B.pair (B.numeral i) (B.pair x y)
def axis (B : Alphabet M) (S : View M) :=
  Axis.lex B (Axis.naturals B) (Axis.lex B (Axis.arguments B S) (Axis.arguments B S))

def run (B : Alphabet M) (p : List Clause) (S : View M) : View M where
  has := (axis B S).has
  mem z q := S.has z ∧ (axis B S).has q ∧ ∃ i x y, label B i x y=q ∧ fire B p i S x y z
  lt := (axis B S).lt

theorem label_unique {u v : M.R} (h : label B i x y = label B j u v) : i=j ∧ x=u ∧ y=v :=
  ⟨B.numeral_inj (B.pair_eq h).1,B.pair_eq (B.pair_eq h).2⟩

theorem legal (p : List Clause) :
    (run B p S).has (label B i x y) ↔
      (Axis.arguments B S).has x ∧ (Axis.arguments B S).has y := by
  rw [run,axis,label]
  dsimp only
  rw [Axis.lex_has,Axis.lex_has]
  exact and_iff_right ⟨_,rfl⟩

theorem unfold_label {p : List Clause} (q : (run B p S).has z) :
    ∃ i x y, label B i x y=z ∧ (Axis.arguments B S).has x ∧ (Axis.arguments B S).has y := by
  obtain ⟨_,_,rfl,⟨i,rfl⟩,x,y,rfl,a,b⟩ := q
  exact ⟨i,x,y,rfl,a,b⟩

theorem entry (h : (run B p S).has (label B i x y)) :
    (run B p S).mem z (label B i x y) ↔ S.has z ∧ fire B p i S x y z := by
  constructor
  · rintro ⟨a,_,_,_,_,e,f⟩
    obtain ⟨rfl,rfl,rfl⟩ := label_unique e
    exact ⟨a,f⟩
  exact fun d => ⟨d.1,h,_,_,_,rfl,d.2⟩

theorem order {u v : M.R} (p : List Clause) :
    (run B p S).lt (label B i x y) (label B j u v) ↔
      M.pred OneY.PairPTO.ACA.lessIndex i j ∨ i=j ∧ (S.lt x u ∨ x=u ∧ S.lt y v) := by
  change (axis B S).lt _ _ ↔ _
  rw [axis,label,label,Axis.lex_lt,Axis.nat_order,Axis.lex_lt,B.numeral_inj.eq_iff]
  rfl

theorem visible (B : Alphabet M) (p : List Clause) (v : View.Visible Γ K) :
    View.Visible Γ (fun x => run B p (K x)) := by
  have e := Axis.args_def B v
  have a := Axis.lex_def B ((Axis.nat_def B).const Γ) (Axis.lex_def B e e)
  refine ⟨a.has,⟨?_⟩,a.lt⟩
  intro Y Δ π m z q h t
  refine (v.has.test m h).and ((a.has.test m t).and (exN ?_))
  intro Z Θ ρ n i b
  refine exR ?_
  intro P Λ σ s x l
  refine exR ?_
  intro Q Ξ τ u y k
  let f := s.trans u
  let g := n.trans f
  let w := m.trans g
  have x' := u.real l
  have i' := f.num b
  have hit := (((num i').numeral B).pair B ((real x').pair B (real k))).eq (real (g.real t))
  exact hit.and (fire_def B p (v.comp w) i' x' k (g.real h))

theorem ready (B : Alphabet M) (p : List Clause) (d : View.Defined S) (h : View.Good B S) :
    Ready B S (run B p S) := by
  have e := (Axis.args_def B (d.const (null M Unit))).atIndex ()
  have a := Axis.args_good h
  have w := Axis.lex_good (Axis.nat_good B) (Axis.lex_good a a e) (Axis.defined_lex B e e)
  exact ⟨w.support,fun _ _ u => ⟨u.1,u.2.1⟩,w.linear,w.wf⟩

def instruction (B : Alphabet M) (p : List Clause) : Instruction B where
  run := run B p
  low := visible B p
  correct := ready B p

theorem levels (B : Alphabet M) (p : List Clause) (H : Height B) {r : ℕ}
    (t : LevelCA M (r+1)) :
    ∃ F : M.F, Runs (instruction B p) H F ∧ View.Good B (total H F) := by
  obtain ⟨F,l⟩ := exists_run (instruction B p) H t
  exact ⟨_,l,l.good⟩

theorem closure {H : Height B} {F : M.F} {a : M.R}
    (h : Runs (instruction B p) H F) (l : H.has a)
    {q : Clause} (inP : q ∈ p)
    (s : (Axis.arguments B (prior H F a)).has x)
    (t : (Axis.arguments B (prior H F a)).has y) :
    ∃ b, (total H F).has b ∧ ∀ z,
      (total H F).mem z b ↔ (prior H F a).has z ∧ q.query (prior H F a) x y z := by
  obtain ⟨i,e⟩ := listed B inP
  have u : (run B p (prior H F a)).has (label B i x y) := (legal _).mpr ⟨s,t⟩
  obtain ⟨b,k,v⟩ := h.produce l u
  exact ⟨b,k,fun z => (v z).trans ((entry u).trans (and_congr Iff.rfl (e _ _ _ _)))⟩

end
#print axioms ready
#print axioms levels
#print axioms closure
end GapStudy.ThreeSort.Local.Program
