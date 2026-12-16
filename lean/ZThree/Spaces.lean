import ZThree.Embedding

/-!
A directed system of actual stage histories. A positive level gives
the recursion and comparison results required here, irrespective of
the complexity subsequently needed for ambient separation.
-/
namespace GapStudy.ThreeSort.Local
open Ledger Program
open OmegaY.PTO.Gap.SetTree (Term)
open Function
variable {M : Model}

structure Basis (M : Model) where
  B : Alphabet M
  t : LevelCA M 1
  ops : List Clause

structure Space (D : Basis M) where
  h : Height D.B
  g : M.F
  valid : Runs (instruction D.B D.ops) h g

namespace Space
variable {D : Basis M} {S T U : Space D}

noncomputable section
def ofHeight (D : Basis M) (H : Height D.B) : Space D :=
  ⟨H,_,(exists_run (instruction D.B D.ops) H D.t).choose_spec⟩

def model (S : Space D) := total S.h S.g
abbrev Label (S : Space D) := {x // S.model.has x}

theorem good (S : Space D) : View.Good D.B S.model := S.valid.good
theorem small (S : Space D) : View.Defined S.model := total_fixed S.h S.g

instance : LE (Space D) := ⟨fun S T => Height.Le S.h T.h⟩
instance : LT (Space D) := ⟨fun S T => Height.Lt S.h T.h⟩

theorem le_refl (S : Space D) : S ≤ S := Height.Le.refl _
theorem le_trans (h : S ≤ T) (k : T ≤ U) : S ≤ U := Height.Le.trans h k
theorem le_total (S T : Space D) : S ≤ T ∨ T ≤ S := Height.Le.total D.t _ _

theorem common (S T : Space D) : ∃ U, S ≤ U ∧ T ≤ U := by
  rcases le_total S T with a|a
  · exact ⟨T,a,le_refl _⟩
  exact ⟨S,le_refl _,a⟩

theorem embedding (h : S ≤ T) : ∃ V : M.F, View.Emb S.model T.model (D.B.edge V) := by
  by_cases m : T ≤ S
  · obtain ⟨V,p⟩ := same_type D.t S.valid T.valid ⟨h,m⟩
    exact ⟨V,.of_iso p T.good (fun a b => D.B.edge_def (Term.const _) a b)⟩
  have l : Height.Lt S.h T.h := ⟨h,m⟩
  obtain ⟨y,a,q⟩ := Height.lt_iff_cut.mp l
  obtain ⟨V,p⟩ := initial_type D.t S.valid T.valid a q
  have r := View.Emb.of_iso p (T.valid.earlier_good _ a)
    (fun x y => D.B.edge_def (Term.const V) x y)
  have v := View.Emb.of_initial (T.valid.earlier_good _ a) (T.valid.initial a)
    (prior_fixed _ _ _)
  have g := r.compose v
  obtain ⟨W,e⟩ := g.encode D.B
  exact ⟨W,by rw [e];exact g⟩

def graph (h : S ≤ T) := (embedding h).choose
theorem emb (h : S ≤ T) : View.Emb S.model T.model (D.B.edge (graph h)) :=
  (embedding h).choose_spec

def move (h : S ≤ T) (x : S.Label) : T.Label :=
  let e := (emb h).full _ x.property
  ⟨e.choose,(emb h).tgt _ _ e.choose_spec⟩

theorem mapped (h : S ≤ T) (x : S.Label) : D.B.edge (graph h) x.val (move h x).val :=
  ((emb h).full x.val x.property).choose_spec

theorem move_eq (h : S ≤ T) (x : S.Label) (y : T.Label) {R}
    (e : View.Emb S.model T.model R) (r : R x.val y.val) : move h x = y :=
  Subtype.ext ((emb h).unique e S.good T.good (mapped h x) r)

theorem move_id (x : S.Label) : move (le_refl S) x = x :=
  move_eq _ x x (.of_initial S.good (.refl _) S.small) ⟨x.property,rfl⟩

theorem move_comp (h : S ≤ T) (k : T ≤ U) (x : S.Label) :
    move (le_trans h k) x = move k (move h x) :=
  move_eq _ x _ ((emb h).compose (emb k)) ⟨_,mapped h x,mapped k _⟩

theorem move_inj (h : S ≤ T) : Injective (move h) := by
  intro x y e
  have v := mapped h x
  rw [e] at v
  exact Subtype.ext ((emb h).inject S.good T.good v (mapped _ _))

theorem move_mem (h : S ≤ T) (x y : S.Label) :
    T.model.mem (move h x).val (move h y).val ↔ S.model.mem x.val y.val :=
  ((emb h).edge _ _ _ _ (mapped h x) (mapped h y)).symm

theorem move_lt (h : S ≤ T) (x y : S.Label) :
    T.model.lt (move h x).val (move h y).val ↔ S.model.lt x.val y.val :=
  ((emb h).order _ _ _ _ (mapped h x) (mapped h y)).symm

theorem move_down (h : S ≤ T) (x : S.Label) (y : T.Label)
    (p : T.model.lt y.val (move h x).val) : ∃ z, move h z = y := by
  obtain ⟨v,l⟩ := (emb h).down _ _ (mapped h x) _ p
  exact ⟨⟨v,(emb h).src _ _ l⟩,move_eq _ _ _ (emb h) l⟩

theorem move_child (h : S ≤ T) (x : S.Label) (y : T.Label)
    (p : T.model.mem y.val (move h x).val) : ∃ z, move h z = y :=
  move_down h x y (T.good.bound _ _ p).2.2

end
#print axioms embedding
#print axioms move_comp
#print axioms move_child
end Space
end GapStudy.ThreeSort.Local
