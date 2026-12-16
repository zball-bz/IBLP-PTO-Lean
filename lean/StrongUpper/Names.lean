import StrongUpper.Last

/-! Names for the lower sorts are old objects. Total decoders make
the two signed quantifiers range over the original old numbers and
reals, including all internally nonstandard numbers. -/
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

namespace Scene
variable (B : Scene)

abbrev R := {r : B.O // Joint.Old.RealName B.H r}
def bit (i : B.N) (x : B.R) := Mem B.rel (B.number i) x.val
def name (x : B.O) : B.R :=
  if h : Joint.Old.RealName B.H x then ⟨x,h⟩ else ⟨B.ω,fun _ => id⟩
def decode (x : B.O) : B.N :=
  if h : Mem B.rel x B.ω then ⟨x.val,(B.H.numbers _).mpr h⟩ else B.tag 0

@[simp] theorem name_eq (x : B.R) : B.name x.val=x := by
  rw [name,dif_pos x.property]

@[simp] theorem decode_eq (i : B.N) : B.decode (B.number i)=i := by
  rw [decode,dif_pos (NatPlus.mem B.H i)];rfl

theorem ext {x y : B.R} (v : ∀ i, B.bit i x ↔ B.bit i y) : x=y := by
  apply Subtype.ext
  apply Image.ext B.H.model
  intro z
  by_cases m : Mem B.rel z B.ω
  · obtain ⟨i,rfl⟩ := NatPlus.numbers B.H z m
    exact v i
  exact iff_of_false (fun l => m (x.property _ l)) (fun l => m (y.property _ l))
end Scene

theorem name_test (t : Object B Γ x) :
    Def B.H Γ (fun y => Joint.Old.RealName B.H (x y)) :=
  allObj (fun _ a _ k => (member k (t.comp _ a)).imp (member k (object_const _)))

theorem name_visible (t : Object B Γ x) : Object B Γ (fun y => (B.name (x y)).val) := by
  refine makeObj ?_
  intro Z Δ π h u k
  have q := t.comp _ h
  exact (((name_test q).and (equal q k)).or
    ((name_test q).neg.and (equal (object_const B.ω) k))).congr fun z => by
      dsimp only [Scene.name,comp_apply]
      split <;> simp_all

theorem decode_visible (t : Object B Γ x) : Object B Γ (fun y => B.number (B.decode (x y))) := by
  refine makeObj ?_
  intro Z Δ π h u k
  have q := t.comp _ h
  have d := member q (object_const B.ω)
  refine ((d.and (equal q k)).or (d.neg.and (equal (object_const (B.number (B.tag 0))) k))).congr ?_
  intro z
  dsimp only [Scene.decode,comp_apply]
  split
  · next v => simp [v];rfl
  · next v => simp [v]

abbrev NumName (f : B.O→B.N) := Named (B.number ∘ f)
abbrev RealName (f : B.O→B.R) := Named (fun x => (f x).val)

theorem decode_named (B : Scene) : NumName B.decode := fun _ _ _ h => decode_visible h
theorem real_named (B : Scene) : RealName B.name := fun _ _ _ h => name_visible h

theorem number_input {i : Y→B.N} (u : Object B Γ (B.number ∘ i)) : Number B Γ i := by
  refine makeNum ?_
  intro Z Δ π e k r
  exact (equal (u.comp _ e) (numeral r)).congr fun _ => (OldInduction.old_inj B.H).eq_iff

theorem on_names {i j : Y→B.N} (p : ℕ) (u : Object B Γ (B.number ∘ i))
    (v : Object B Γ (B.number ∘ j)) :
    Def B.H Γ (fun y => Eliminate.relation B.H p (i y) (j y)) := by
  let σ := fun k (x : (Y × B.O) × B.O) => if k=0 then x.1.2 else if k=1 then x.2 else B.ω
  refine useObj u (useObj (v.fst (slot B)) (P:=fun z : (Y × B.O) × B.O =>
    (BareRun.formula p).eval B.rel B.ω z.1.2 z.2) ?_)
  refine (Def.head B.H ((BareRun.formula p).small 2 0 1) σ ?_).congr ?_
  · intro k
    unfold σ
    split
    · exact (Term.snd B.H Γ _).fst _
    split
    · exact Term.snd _ _ _
    exact Term.const _ (.old B.H.shared)
  intro x
  rw [EdgeCode.Sat,(BareRun.formula p).read]
  rfl

#print axioms Scene.ext
#print axioms on_names
end
end GapStudy.GapNext.StrongUpper
