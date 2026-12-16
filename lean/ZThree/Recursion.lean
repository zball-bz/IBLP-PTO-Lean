import ZThree.Relations

/-!
A low transition may quantify over numbers and reals and use any
given family parameters. The recursion is obtained in the actual
level-one fragment by taking the union of good partial solutions.
No induction on an externally well-founded relation is used.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Ground M} {X : Type} {Γ : Ctx M X}
    {r : ℕ} {x y : M.R} {u v F G : M.F}

/-- Rows are arbitrary subsets of the real sort. -/
structure Recursion (B : Ground M) where
  domain : M.R → Prop
  prior : M.R → M.R → Prop
  step : M.F → M.R → M.R → Prop
  dom_def : Unary (M:=M) domain
  prev_def : Binary (M:=M) prior
  step_def : ∀ {X : Type} {Γ : Ctx M X} {a b c},
    Term Γ.fam a → Term Γ.real b → Term Γ.real c →
    Simple Γ (fun x => step (a x) (b x) (c x))
  dep : ∀ {F G i}, domain i →
    (∀ j, domain j → prior j i → ∀ y, B.edge F j y ↔ B.edge G j y) →
    ∀ y, step F i y ↔ step G i y
  wf : InternalWF M domain prior

namespace Recursion
variable (S : Recursion B)

def Correct (u F : M.F) :=
  ∀ i, M.upper i u → S.domain i ∧
    (∀ j, S.domain j → S.prior j i → M.upper j u) ∧
    ∀ y, B.edge F i y ↔ S.step F i y

def Seen (i : M.R) := ∃ u F, S.Correct u F ∧ M.upper i u

def Hit (i y : M.R) := ∃ u F, S.Correct u F ∧ M.upper i u ∧ B.edge F i y

def Solves (F : M.F) :=
  ∀ i, S.domain i → ∀ y, B.edge F i y ↔ S.step F i y

theorem correct_def {a b : X → M.F} (l : Term Γ.fam a) (m : Term Γ.fam b) :
    Simple Γ (fun x => S.Correct (a x) (b x)) := by
  unfold Correct
  refine allR ?_
  intro X Γ π n i t
  refine (Simple.elem t (n.fam l)).imp ((S.dom_def t).and (Simple.and ?_ ?_))
  · refine allR ?_
    intro Y Δ ρ r j h
    exact (S.dom_def h).imp ((S.prev_def h (r.real t)).imp (Simple.elem h ((n.trans r).fam l)))
  refine allR ?_
  intro Y Δ ρ r j h
  exact (B.edge_def ((n.trans r).fam m) (r.real t) h).iff
    (S.step_def ((n.trans r).fam m) (r.real t) h)

theorem seen_def : Exist 1 (realCtx M) S.Seen := by
  unfold Seen
  refine exF ?_
  intro X Γ π m a h
  refine exF ?_
  intro Y Δ ρ n b k
  exact ((S.correct_def (n.fam h) k).and
    (Simple.elem ((m.trans n).real (realId M)) (n.fam h))).toDef _ _

theorem hit_def : BinaryAt (M:=M) false 1 S.Hit := by
  intro X Γ i y h l
  unfold Hit
  refine exF ?_
  intro Y Δ π m a s
  refine exF ?_
  intro Z Θ ρ n b k
  let e := m.trans n
  exact ((S.correct_def (n.fam s) k).and ((Simple.elem (e.real h) (n.fam s)).and
    (B.edge_def k (e.real h) (e.real l)))).toDef _ _

theorem unique_on (a : S.Correct u F) (b : S.Correct v G)
    (i : M.R) (h : M.upper i u) (k : M.upper i v) :
    ∀ y, B.edge F i y ↔ B.edge G i y := by
  let P := fun j => M.upper j u → M.upper j v → ∀ y, B.edge F j y ↔ B.edge G j y
  have d : Simple (realCtx M) P := by
    refine (Simple.elem (realId M) (Term.const u)).imp
      ((Simple.elem (realId M) (Term.const v)).imp (allR ?_))
    intro X Γ π m y t
    exact (B.edge_def (Term.const F) (m.real (realId M)) t).iff
      (B.edge_def (Term.const G) (m.real (realId M)) t)
  refine S.wf.simple B.low d ?_ i (a _ h).1 h k
  intro j dj ih hu hv z
  have q : ∀ p, S.domain p → S.prior p j → ∀ y, B.edge F p y ↔ B.edge G p y :=
    fun p dp l => ih p dp l ((a _ hu).2.1 p dp l) ((b _ hv).2.1 p dp l)
  exact ((a j hu).2.2 z).trans ((S.dep dj q z).trans ((b j hv).2.2 z).symm)

theorem agree (a : S.Correct u F) (m : M.upper x u) (y : M.R) :
    S.Hit x y ↔ B.edge F x y := by
  constructor
  · rintro ⟨_,_,b,l,d⟩
    exact (S.unique_on b a x l m y).mp d
  exact fun d => ⟨_,_,a,m,d⟩

theorem union_correct (dom : ∀ i, M.upper i u ↔ S.Seen i)
    (hit : ∀ i y, B.edge F i y ↔ S.Hit i y) : S.Correct u F := by
  intro i m
  obtain ⟨v,G,a,b⟩ := (dom i).mp m
  obtain ⟨d,l,r⟩ := a i b
  refine ⟨d,fun j dj w => (dom j).mpr ⟨_,_,a,l j dj w⟩,?_⟩
  have t : ∀ j, M.upper j v → ∀ y, B.edge F j y ↔ B.edge G j y :=
    fun j e y => (hit j y).trans (S.agree a e y)
  exact fun y => (t i b y).trans ((r y).trans (S.dep d (fun j dj z => t j (l j dj z)) y).symm)

theorem extend (a : S.Correct u F) (d : S.domain x)
    (m : ∀ j, S.domain j → S.prior j x → M.upper j u) : S.Seen x := by
  by_cases p : M.upper x u
  · exact ⟨_,_,a,p⟩
  obtain ⟨v,b⟩ := unary_family B.low (P:=fun j => M.upper j u ∨ j=x)
    (fun h => (Simple.elem h (Term.const _)).or (Simple.eqR h (Term.const _)))
  let R := fun j y => (M.upper j u ∧ B.edge F j y) ∨ (j=x ∧ S.step F x y)
  have r : Binary (M:=M) R := by
    intro X Γ j y t h
    exact ((Simple.elem t (Term.const _)).and (B.edge_def (Term.const _) t h)).or
      ((Simple.eqR t (Term.const _)).and (S.step_def (Term.const _) (Term.const _) h))
  obtain ⟨G,g⟩ := binary_family B r
  have eq (j) (w : M.upper j u) (y) : B.edge G j y ↔ B.edge F j y := by
    have n : j ≠ x := fun e => p (e ▸ w)
    simp only [g,R,w,true_and,n,false_and,or_false]
  refine ⟨v,G,?_,(b x).mpr (.inr rfl)⟩
  intro i l
  rcases (b i).mp l with t|rfl
  · obtain ⟨di,h,f⟩ := a i t
    refine ⟨di,fun j dj z => (b _).mpr (.inl (h j dj z)),?_⟩
    exact fun y => (eq i t y).trans ((f y).trans (S.dep di (fun j dj z => eq j (h j dj z)) y).symm)
  refine ⟨d,fun j dj z => (b _).mpr (.inl (m _ dj z)),?_⟩
  intro y
  have w : B.edge G i y ↔ S.step F i y := by simp [g,R,p]
  exact w.trans (S.dep d (fun j dj z => eq j (m _ dj z)) y).symm

theorem solve (t : LevelCA M (r+1)) : ∃ F, S.Solves F := by
  have small := t.weaken (show 1 ≤ r+1 by omega)
  obtain ⟨u,l⟩ := S.seen_def.realizeR small
  obtain ⟨F,w⟩ := positive_family B small S.hit_def
  have a := S.union_correct l w
  have h : ∀ i, S.domain i → M.upper i u := by
    exact S.wf.simple B.low (Simple.elem (realId M) (Term.const u)) fun _ d m =>
      (l _).mpr (S.extend a d m)
  exact ⟨F,fun i d => (a i (h i d)).2.2⟩

theorem unique (a : S.Solves F) (b : S.Solves G) (i : M.R) (h : S.domain i) :
    ∀ y, B.edge F i y ↔ B.edge G i y := by
  obtain ⟨u,l⟩ := unary_family B.low S.dom_def
  exact S.unique_on (u:=u) (v:=u)
    (fun j m => ⟨(l j).mp m,fun _ d _ => (l _).mpr d,a j ((l j).mp m)⟩)
    (fun j m => ⟨(l j).mp m,fun _ d _ => (l _).mpr d,b j ((l j).mp m)⟩)
    i ((l i).mpr h) ((l i).mpr h)

#print axioms correct_def
#print axioms union_correct
#print axioms solve
#print axioms unique
end Recursion
end GapStudy.ThreeSort.Local
