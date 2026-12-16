import StrongUpper.Runs

/-! Finite concatenation of independent programs and adjoining
one recursive call. Every old predicate retains exactly its
original interpretation, also at nonstandard stages. -/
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

def solved (F : Script B m) : Table B m := Classical.choose (runs F)
theorem solution (F : Script B m) : Runs F (solved F) := Classical.choose_spec (runs F)

def Includes (F : Script B m) (L : Script B n) (f : Fin m → Fin n) :=
  StrictMono f ∧ ∀ i, L (f i)=(F i).rename f

namespace Includes
variable {F : Script B m} {L : Script B n} {f : Fin m → Fin n}
    (h : Includes F L f)
include h

theorem project {R : Table B n} (r : Runs L R) : Runs F (R ∘ f) := by
  refine ⟨fun _ _ u _ _ _ k i => r.outer u _ k (f i),fun i => r.valid (f i),?_⟩
  intro i t x
  have q : (fun j => clip R (f i) (stamp t) (f j))=clip (R ∘ f) i (stamp t) := by
    funext j z
    simp only [clip,comp_apply,h.1.lt_iff_lt,h.1.injective.eq_iff]
  change R (f i) (key t x) ↔ _
  rw [r.read,h.2,Expr.renamed,q]

theorem consistent : solved L ∘ f=solved F :=
  (h.project (solution L)).unique (solution F)

theorem read (p : Expr B m) (a : B.O) :
    (p.rename f).eval (solved L) a ↔ p.eval (solved F) a := by
  rw [p.renamed]
  rw [show (fun i => solved L (f i))=solved F from h.consistent]

end Includes

def join (F : Script B m) (L : Script B n) : Script B (m+n) :=
  Fin.append (fun i => (F i).rename (Fin.castAdd n)) (fun i => (L i).rename (Fin.natAdd m))

theorem join_left (F : Script B m) (L : Script B n) : Includes F (join F L) (Fin.castAdd n) :=
  ⟨Fin.strictMono_castAdd _,fun _ => Fin.append_left ..⟩

theorem join_right (F : Script B m) (L : Script B n) : Includes L (join F L) (Fin.natAdd m) :=
  ⟨Fin.strictMono_natAdd _,fun _ => Fin.append_right ..⟩

def attach (F : Script B m) (p : Expr B (m+1)) : Script B (m+1) :=
  Fin.snoc (fun i => (F i).rename Fin.castSucc) p

theorem included (F : Script B m) (p : Expr B (m+1)) : Includes F (attach F p) Fin.castSucc :=
  ⟨Fin.strictMono_castSucc,fun _ => Fin.snoc_castSucc ..⟩

theorem prior (F : Script B m) (p : Expr B (m+1)) (t : B.O) :
    clip (solved (attach F p)) (Fin.last m) t ∘ Fin.castSucc=solved F := by
  refine Eq.trans ?_ (included F p).consistent
  funext i x
  exact propext (and_iff_right (.inl (Fin.castSucc_lt_last i)))

theorem newest (F : Script B m) (p : Expr B (m+1)) (t : Stage B) (x : B.O) :
    solved (attach F p) (Fin.last m) (key t x) ↔
      p.eval (clip (solved (attach F p)) (Fin.last m) (stamp t)) (key t x) := by
  rw [(solution _).read,show attach F p (Fin.last m)=p from Fin.snoc_last ..]

#print axioms Includes.consistent
#print axioms newest
end
end GapStudy.GapNext.StrongUpper
