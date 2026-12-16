import ZThree.Ledger

/-!
Existence, coherence and internal well-foundedness of a cumulative
hierarchy for a low successor instruction at any given height.
All assertions about the generating history use the original real
and family domains.
-/
namespace GapStudy.ThreeSort.Local.Ledger
open Production Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {H : Height B} {o : Instruction B}
    {X : Type} {Γ : Ctx M X} {p : X → M.R} {f : X → M.F}
    {i j x y : M.R} {F G : M.F} {r : ℕ}

noncomputable section
def prior (H : Height B) (F : M.F) (i : M.R) := aggregate (below H i) (row B F)
def total (H : Height B) (F : M.F) := aggregate H.has (row B F)

theorem prior_def (H : Height B) (t : Term Γ.fam f) (a : Term Γ.real p) :
    View.Visible Γ (fun w => prior H (f w) (p w)) := by
  refine aggregate_def (V:=fun w => row B (f w)) (S:=fun w => below H (p w)) ?_ ?_
  · exact ⟨fun m _ j => (H.has_def j).and (H.lt_def j (m.real a))⟩
  exact fun _ m _ u => row_def B (m.fam t) u

theorem total_def (H : Height B) (t : Term Γ.fam f) :
    View.Visible Γ (fun w => total H (f w)) :=
  aggregate_def (V:=fun w => row B (f w)) (One.fixed H.has_def)
    (fun _ m _ u => row_def B (m.fam t) u)

theorem prior_fixed (H : Height B) (F : M.F) (i : M.R) :
    View.Defined (prior H F i) := aggregate_fixed (below_def _ _) (rows _ _)
theorem total_fixed (H : Height B) (F : M.F) :
    View.Defined (total H F) := aggregate_fixed H.has_def (rows _ _)

theorem aggregate_congr {S : M.R → Prop} {V W : M.R → View M}
    (h : ∀ j, S j → V j = W j) : aggregate S V = aggregate S W := by
  have f : (fun x => ∃ j, S j ∧ (V j).has x) = fun x => ∃ j, S j ∧ (W j).has x :=
    funext fun _ => propext (exists_congr fun j => and_congr_right fun a => by rw [h _ a])
  have b : (fun x y => ∃ j, S j ∧ (V j).mem x y) = fun x y => ∃ j, S j ∧ (W j).mem x y :=
    funext fun _ => funext fun _ =>
      propext (exists_congr fun j => and_congr_right fun a => by rw [h _ a])
  have t : (fun x y => ∃ j, S j ∧ (V j).lt x y) = fun x y => ∃ j, S j ∧ (W j).lt x y :=
    funext fun _ => funext fun _ =>
      propext (exists_congr fun j => and_congr_right fun a => by rw [h _ a])
  unfold aggregate
  rw [f,b,t]

def equation (o : Instruction B) (H : Height B) (F : M.F) (i z : M.R) :=
  write B (Added B (prior H F i) (o.run (prior H F i)) i) z

def scheme (o : Instruction B) (H : Height B) : Recursion B.toGround where
  domain := H.has
  prior := H.lt
  step := equation o H
  dom_def := H.has_def
  prev_def := H.lt_def
  step_def := by
    intro X Γ a b c t u v
    let d := prior_def H t u
    exact write_def B (added_def B d (o.low d) u) v
  dep := by
    intro F G i _ p y
    have h : prior H F i = prior H G i := by
      refine aggregate_congr ?_
      intro j a
      exact congrArg (parse B) (funext fun z => propext (p j a.1 a.2 z))
    unfold equation
    rw [h]
  wf := H.wf

def Runs (o : Instruction B) (H : Height B) (F : M.F) := (scheme o H).Solves F

theorem exists_run (o : Instruction B) (H : Height B) (t : LevelCA M (r+1)) :
    ∃ F, Runs o H F := (scheme o H).solve t

namespace Runs

theorem equation_row (s : Runs o H F) (a : H.has i) :
    row B F i = Added B (prior H F i) (o.run (prior H F i)) i := by
  have e : B.edge F i = equation o H F i := funext fun _ => propext (s i a _)
  rw [row,e]
  exact parse_write _ _

theorem fresh_time (s : Runs o H F) (a : H.has i) (p : (row B F i).has x) :
    ∃ y, B.pair i y=x := by
  rw [s.equation_row a] at p
  obtain ⟨y,h,_⟩ := p
  exact ⟨_,h⟩

theorem stratum_at (s : Runs o H F) (a : H.has i) (h : View.Good B (prior H F i)) :
    Stratum B (prior H F i) (row B F i) := by
  have d := prior_fixed H F i
  rw [s.equation_row a]
  refine stratum (o.correct d h) (o.defined d) d (H.supported a) ?_
  rintro x ⟨j,⟨k,l⟩,w⟩ ⟨y,e,_⟩
  obtain ⟨z,t⟩ := s.fresh_time k w
  obtain rfl := (B.pair_eq (e.trans t.symm)).1
  exact H.irrefl _ a l

theorem earlier_good (s : Runs o H F) (i : M.R) (a : H.has i) :
    View.Good B (prior H F i) := by
  let P := fun x => View.Good B (prior H F x)
  have d : Simple (realCtx M) P :=
    View.good_def B (prior_def H (Term.const F) (realId M))
  refine H.wf.simple B.low d ?_ i a
  intro x h ih
  exact (Section.before h).good (V:=row B F)
    (fun _ e => s.stratum_at e.1 (ih _ e.1 e.2)) (rows B F)

theorem sound (s : Runs o H F) : SoundOn H H.has (row B F) :=
  fun i a => s.stratum_at a (s.earlier_good i a)

theorem good (s : Runs o H F) : View.Good B (total H F) :=
  (Section.full H).good s.sound (rows _ _)

theorem initial (s : Runs o H F) (a : H.has i) : View.Initial (prior H F i) (total H F) :=
  (Section.full H).previous s.sound a

theorem produce (s : Runs o H F) (a : H.has i) (p : (o.run (prior H F i)).has x) :
    ∃ y, (total H F).has y ∧ EqualRow (total H F) (o.run (prior H F i)) y x := by
  have d := prior_fixed H F i
  have q := o.correct d (s.earlier_good i a)
  have t := representative q (o.defined d) p i
  rw [←s.equation_row a] at t
  rcases t with ⟨y,b,e⟩|⟨y,b,e⟩
  · exact ⟨_,(s.initial a).has _ b,fun z => ((s.initial a).mem z y b).symm.trans (e z)⟩
  exact ⟨_,⟨i,a,b⟩,fun z => ((Section.full H).belongs s.sound a b).trans (e z)⟩

theorem unique (s : Runs o H F) (t : Runs o H G) : total H F = total H G := by
  refine aggregate_congr ?_
  intro i u
  exact congrArg (parse B) (funext fun _ => propext ((scheme o H).unique s t i u _))

end Runs
end
#print axioms exists_run
#print axioms Runs.good
#print axioms Runs.produce
#print axioms Runs.unique
end GapStudy.ThreeSort.Local.Ledger
