import StrongUpper.Strict

/-! Store each presentation as a separate payload. The time
component is ordinal; there is no recursion between presentations
of a single order type. -/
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
variable {A : Arena B} {I E J₀ L : B.R} {h g p : B.O} {i₀ j₀ : B.N}
variable {s₀ d₀ h₀ k₀ : B.O→B.R} {w₀ : B.O→B.O}

def payload (I E x : B.R) := box I.val (box E.val x.val)
def firstReal (x : B.O) := B.name (fst (snd x))
def nextReal (x : B.O) := B.name (fst (snd (snd x)))
def lastReal (x : B.O) := B.name (snd (snd (snd x)))

theorem name_first (B : Scene) : RealName (B:=B) firstReal :=
  (real_named B).compose ((named_snd B).left)
theorem name_next (B : Scene) : RealName (B:=B) nextReal :=
  (real_named B).compose ((named_snd B).right.left)
theorem name_last (B : Scene) : RealName (B:=B) lastReal :=
  (real_named B).compose ((named_snd B).right.right)

@[simp] theorem read_I (t : Stage B) (x : B.R) : firstReal (key t (payload I E x))=I := by
  simp [firstReal,key,payload]
@[simp] theorem read_E (t : Stage B) (x : B.R) : nextReal (key t (payload I E x))=E := by
  simp [nextReal,key,payload]
@[simp] theorem read_x (t : Stage B) (x : B.R) : lastReal (key t (payload I E x))=x := by
  simp [lastReal,key,payload]

theorem name_payload (a : RealName s₀) (b : RealName d₀) (c : RealName h₀) :
    Named (fun x => payload (s₀ x) (d₀ x) (h₀ x)) := a.boxed (b.boxed c)

theorem exprShows (A : Arena B) (a : RealName s₀) (b : RealName d₀) (c : Named w₀) :
    Relative (B:=B) (fun _ x => Shows A (s₀ x) (d₀ x) (w₀ x)) :=
  Relative.atom fun _ _ x q => shows_test A (s:=s₀ ∘ x) (q:=d₀ ∘ x) (a _ q) (b _ q) (c _ q)

theorem exprAddress (A : Arena B) (a : RealName s₀) (b : RealName d₀) (c : RealName h₀)
    (d : RealName k₀) :
    Relative (B:=B) (fun _ x => Strong.address A (s₀ x) (d₀ x) (h₀ x)=k₀ x) :=
  Relative.atom fun _ _ x q => address_test A (a:=s₀ ∘ x) (b:=d₀ ∘ x)
    (c:=h₀ ∘ x) (d:=k₀ ∘ x) (a _ q) (b _ q) (c _ q) (d _ q)

theorem exprCut (A : Arena B) (a : RealName s₀) (b : RealName d₀) (c : RealName h₀)
    (d : RealName k₀) :
    Relative (B:=B) (fun _ x => Strong.Cut A (s₀ x) (d₀ x) (h₀ x) (k₀ x)) :=
  Relative.atom fun _ _ x q => cut_test A (a:=s₀ ∘ x) (b:=d₀ ∘ x)
    (c:=h₀ ∘ x) (d:=k₀ ∘ x) (a _ q) (b _ q) (c _ q) (d _ q)

theorem RealName.subst {f : B.O→B.O} (a : RealName s₀) (h : Named f) :
    RealName (s₀ ∘ f) := a.compose h

#print axioms exprShows
#print axioms exprCut
end
end GapStudy.GapNext.StrongUpper
