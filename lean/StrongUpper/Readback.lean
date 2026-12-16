import StrongUpper.Payload

/-! Read either the entire new family or just its restriction to
an earlier part. Invalid triples make no contribution. -/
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

def lookup (A : Arena B) (P : B.R→B.R→Prop) (T : Channel B) (z : B.R) :=
  ∃ I E x t, Shows A I E t ∧ Strong.address A I E x=z ∧ P I E ∧
    T (box t (payload I E x))

def accepted (A : Arena B) (T : Channel B) (z : B.R) :=
  lookup A (fun _ _ => True) T z

def prefixAt (A : Arena B) (T : Channel B) (J L z : B.R) :=
  lookup A (fun I E => Strong.Cut A I E J L) T z

theorem lookup_test (A : Arena B) {T : Claim B} (g : Relative T) (v : RealName h₀)
    {P : B.O→B.R→B.R→Prop}
    (ok : ∀ {f : B.O→B.O} {I E : B.O→B.R}, Named f → RealName I → RealName E →
      Relative (B:=B) (fun _ z => P (f z) (I z) (E z))) :
    Relative (fun t z => lookup A (P z) (T t) (h₀ z)) := by
  unfold lookup
  refine Relative.exReal ?_
  intro f I f0 i
  refine Relative.exReal ?_
  intro b E b0 e
  refine Relative.exReal ?_
  intro c x c0 w
  refine Relative.exObj ?_
  intro d t d0 u
  have l := b0.compose (c0.compose d0)
  have p := f0.compose l
  have a := RealName.subst i l
  have r := RealName.subst e (c0.compose d0)
  have z := RealName.subst w d0
  exact (exprShows A a r u).and ((exprAddress A a r z (RealName.subst v p)).and
    ((ok p a r).and (g.pull (u.boxed (name_payload a r z)))))

theorem prefix_test (A : Arena B) {T : Claim B} (g : Relative T) (a : RealName s₀)
    (b : RealName d₀) (v : RealName h₀) :
    Relative (fun t z => prefixAt A (T t) (s₀ z) (d₀ z) (h₀ z)) :=
  lookup_test A g v (P:=fun z I E => Strong.Cut A I E (s₀ z) (d₀ z))
    (fun f i e => exprCut A i e (RealName.subst a f) (RealName.subst b f))

theorem answer_presented (A : Arena B) {H : Channel B} (g : Actual H) :
    Presented B (accepted A H) := by
  apply lookup_test A (T:=fun _ => H) g (real_named B) (P:=fun _ _ _ => True)
  intro f i e a b c
  exact Relative.atom (P:=fun _ => True) (plain_true B)

theorem prefix_presented (A : Arena B) {H : Channel B} (g : Actual H) (J L : B.R) :
    Presented B (prefixAt A H J L) :=
  prefix_test A (T:=fun _ => H) g (s₀:=fun _ => J) (d₀:=fun _ => L)
    (named_const J.val) (named_const L.val) (real_named B)

#print axioms answer_presented
#print axioms prefix_presented
end
end GapStudy.GapNext.StrongUpper
