import StrongUpper.OldReal

/-! One distinguished predicate remains free while finite completed
programs are concatenated. A use of this predicate in a recursion
will be read against the strict preceding part of the last phase. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}

def Named (f : B.O→B.O) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (x : Y→B.O), Object B Γ x → Object B Γ (f ∘ x)

theorem named_id (B : Scene) : Named (B:=B) id := fun _ _ _ t => t
theorem named_const (b : B.O) : Named (fun _ : B.O => b) := fun _ _ _ _ => object_const _
theorem Named.compose {u v : B.O→B.O} (p : Named u) (q : Named v) : Named (u ∘ v) :=
  fun _ _ _ h => p _ (q _ h)
theorem Named.boxed {u v : B.O→B.O} (p : Named u) (q : Named v) :
    Named (fun x => box (u x) (v x)) := fun _ _ _ h => code_box (p _ h) (q _ h)
theorem Named.left {u : B.O→B.O} (p : Named u) :
    Named (fst ∘ u) := fun _ _ _ h => code_fst (p _ h)
theorem Named.right {u : B.O→B.O} (p : Named u) :
    Named (snd ∘ u) := fun _ _ _ h => code_snd (p _ h)
theorem named_fst (B : Scene) : Named (B:=B) fst := (named_id B).left
theorem named_snd (B : Scene) : Named (B:=B) snd := (named_id B).right

abbrev Channel (B : Scene) := B.O→Prop
abbrev Claim (B : Scene) := Channel B → B.O → Prop

def extendBy (R : Table B m) (T : Channel B) : Table B (m+1) := Fin.snoc R T
def lift (f : Fin m→Fin n) : Fin (m+1)→Fin (n+1) :=
  Fin.lastCases (Fin.last _) (fun i => (f i).castSucc)

theorem extended {F : Script B m} {L : Script B n} {f : Fin m→Fin n}
    (e : Includes F L f) (T : Channel B) :
    extendBy (solved L) T ∘ lift f=extendBy (solved F) T := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [lift,extendBy]
  | cast i =>
    simp only [lift,comp_apply,Fin.lastCases_castSucc,extendBy,Fin.snoc_castSucc]
    exact congrFun e.consistent _

def Relative (P : Claim B) :=
  ∃ (m : ℕ) (F : Script B m) (p : Expr B (m+1)),
    ∀ T x, p.eval (extendBy (solved F) T) x ↔ P T x
def Actual (P : Channel B) := Relative (fun _ => P)

namespace Relative
variable {P Q : Claim B}

theorem congr (a : Relative P) (e : ∀ T x, P T x ↔ Q T x) : Relative Q :=
  (show P=Q from funext fun _ => funext fun _ => propext (e _ _)) ▸ a

theorem atom {P : Channel B} (u : Unary B P) : Relative (fun _ => P) :=
  ⟨0,Fin.elim0,.atom _ u,fun _ _ => Iff.rfl⟩

theorem query (B : Scene) : Relative (B:=B) (fun T x => T x) :=
  ⟨0,Fin.elim0,.ask (Fin.last _),fun T x => by
    change extendBy _ T (Fin.last _) x ↔ _
    rw [extendBy,Fin.snoc_last]⟩

theorem neg (a : Relative P) : Relative (fun T x => ¬P T x) := by
  obtain ⟨m,F,p,e⟩ := a
  exact ⟨m,F,.neg p,fun _ _ => not_congr (e _ _)⟩

theorem and (a : Relative P) (b : Relative Q) : Relative (fun T x => P T x ∧ Q T x) := by
  obtain ⟨m,F,p,e⟩ := a
  obtain ⟨n,L,q,t⟩ := b
  refine ⟨_,join F L,.both (p.rename (lift (Fin.castAdd n))) (q.rename (lift (Fin.natAdd m))),
    fun T x => and_congr ?_ ?_⟩
  · refine (p.renamed ..).trans ?_
    rw [show (fun i => extendBy (solved (join F L)) T (lift (Fin.castAdd n) i))=_ from
      extended (join_left F L) T];exact e _ _
  refine (q.renamed ..).trans ?_
  rw [show (fun i => extendBy (solved (join F L)) T (lift (Fin.natAdd m) i))=_ from
    extended (join_right F L) T];exact t _ _

theorem existsOver (a : Relative P) {L : B.O→B.O→Prop} (e : Relation B L) :
    Relative (fun T x => ∃ y, L x y ∧ P T y) := by
  obtain ⟨m,F,p,h⟩ := a
  refine ⟨m,F,.over L e p,fun T x => ?_⟩
  exact exists_congr fun y => (and_iff_right trivial).trans (and_congr Iff.rfl (h _ _))

theorem pull (a : Relative P) {f : B.O→B.O} (v : Named f) :
    Relative (fun T x => P T (f x)) :=
  (a.existsOver (L:=fun x y => f x=y) (fun _ _ _ _ t r => equal (v _ t) r)).congr
    fun _ _ => by simp

end Relative
#print axioms Relative.and
#print axioms Relative.pull
end
end GapStudy.GapNext.StrongUpper
