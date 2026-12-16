import ThreeSort.Henkin
import RealGap.Theory

/-! Cross-track interpretation. A set representing all the reals
suffices for low comprehension, by *ambient* bounded separation.
We use the same numbers, represented reals and comparison programs.
No asserted bound on the class of all families is used. -/
namespace GapStudy.Joint
open ThreeSort RealGap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.BoundedDef
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {d : U}

abbrev RealSort (V : ℕ → U → U → Prop) := {u : U // RealObj V u}
abbrev FamilySort (V : ℕ → U → U → Prop) := {u : U // ∀ x, Mem V x u → RealObj V x}

def AllReals (V : ℕ → U → U → Prop) (d : U) := ∀ x, Mem V x d ↔ RealObj V x

def view (H : HeadData V) : ThreeSort.Model where
  N := Num V
  R := RealSort V
  F := FamilySort V
  num := ⟨⟨_,(H.numbers _).mpr H.least.1.1.choose_spec.1⟩⟩
  real := ⟨⟨H.omega,fun i h => (H.numbers _).mpr h⟩⟩
  fam := by
    obtain ⟨z,_,e⟩ := PacketTower.zero H
    exact ⟨⟨z,fun i h => (e i h).elim⟩⟩
  pred := Eliminate.relation H
  lower := fun i x => Mem V i.val x.val
  upper := fun x y => Mem V x.val y.val
  real_ext := by
    intro x y h
    exact Subtype.ext (Check.ext H _ _ fun u =>
      ⟨fun p => (h ⟨u,x.property _ p⟩).mp p,fun p => (h ⟨u,y.property _ p⟩).mpr p⟩)
  fam_ext := by
    intro x y h
    exact Subtype.ext (Check.ext H _ _ fun u =>
      ⟨fun p => (h ⟨u,x.property _ p⟩).mp p,fun p => (h ⟨u,y.property _ p⟩).mpr p⟩)

theorem reals (H : HeadData V) : Arithmetic.Reals (view H) = Reduct.Reals V := by
  funext W
  exact propext ⟨fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩,fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩

theorem numeric (H : HeadData V) : Arithmetic.Numeric (view H) := by
  unfold Arithmetic.Numeric
  rw [reals]
  exact Reglue.arithmetic H

theorem tests (H : HeadData V) (p : ℕ) {x y : X → Num V}
    (a : Term Γ (fun i => (x i).val)) (b : Term Γ (fun i => (y i).val)) :
    Def V Γ (fun i => Eliminate.relation H p (x i) (y i)) := by
  let e := fun (j : ℕ) (i : X) =>
    if j = 0 then OldInduction.old H (x i) else if j = 1 then OldInduction.old H (y i)
    else NatPlus.wObj H
  have ok (j : ℕ) : Term Γ (fun i => (e j i).val) := by
    by_cases h : j = 0
    · simp only [e,if_pos h]; exact a
    by_cases l : j = 1
    · simp only [e,if_neg h,if_pos l]; exact b
    simp only [e,if_neg h,if_neg l]; exact Term.const H.omega
  apply (Def.head H ((BareRun.formula p).small 2 0 1) e ok).congr
  intro i
  rw [EdgeCode.Sat,(BareRun.formula p).read]
  rfl

structure Uses (Γ : Set (X → U)) (s : X → Env (view H)) : Prop where
  n : ∀ j, Term Γ (fun a => ((s a).n j).val)
  r : ∀ j, Term Γ (fun a => ((s a).r j).val)
  f : ∀ j, Term Γ (fun a => ((s a).f j).val)

def code (H : HeadData V) (k : Kind) : (view H).Val k → U := by
  cases k with
  | num => exact Subtype.val
  | real => exact Subtype.val

theorem Uses.bind {s : X → Env (view H)} (h : Uses Γ s) (k : Kind) :
    Uses (up Γ (code H k)) (fun a => (s a.1).bind k a.2) := by
  cases k
  · constructor
    · rintro (_|j)
      · exact Term.snd _ _
      exact (h.n j).fst _
    · exact fun j => (h.r j).fst _
    · exact fun j => (h.f j).fst _
  constructor
  · exact fun j => (h.n j).fst _
  · rintro (_|j)
    · exact Term.snd _ _
    exact (h.r j).fst _
  · exact fun j => (h.f j).fst _

def universeOf (H : HeadData V) (d : U) : Kind → U
  | .num => H.omega
  | .real => d

theorem bound (H : HeadData V) (h : AllReals V d) (k : Kind) (u : U) :
    Mem V u (universeOf H d k) ↔ ∃ y, code H k y = u := by
  cases k with
  | num => exact BoundedDef.numbers H _
  | real =>
    exact (h u).trans ⟨fun m => ⟨⟨u,m⟩,rfl⟩,by
      rintro ⟨x,rfl⟩
      exact x.property⟩

theorem bounded_low (w : AllReals V d) (p : Low) {s : X → Env (view H)}
    (h : Uses Γ s) : Def V Γ (fun x => p.eval (s x)) := by
  induction p generalizing X with
  | eq i j => exact (Def.eq (h.n i) (h.n j)).congr (fun _ => Subtype.val_inj)
  | rel p i j => exact tests H p (x:=fun a => (s a).n i) (y:=fun a => (s a).n j) (h.n i) (h.n j)
  | mem i j => exact Def.mem (h.n i) (h.r j)
  | elem i j => exact Def.mem (h.r i) (h.f j)
  | neg _ ih => exact (ih h).neg
  | and _ _ ih jh => exact (ih h).and (jh h)
  | all k _ ih => exact (ih (h.bind k)).all (bound H w k)

theorem binding (ρ : Env (view H)) (k : Kind) :
    Uses {code H k} (fun x => ρ.bind k x) := by
  cases k
  · constructor
    · rintro (_|j)
      · exact .inl rfl
      exact Term.const (ρ.n j).val
    · exact fun j => Term.const (ρ.r j).val
    · exact fun j => Term.const (ρ.f j).val
  constructor
  · exact fun j => Term.const (ρ.n j).val
  · rintro (_|j)
    · exact .inl rfl
    exact Term.const (ρ.r j).val
  · exact fun j => Term.const (ρ.f j).val

theorem low (H : HeadData V) (w : AllReals V d) : LowCA (view H) := by
  intro k p ρ
  have pr := bounded_low w p (binding ρ k)
  obtain ⟨u,l,r⟩ := pr.separate H (universeOf H d k) (fun x => (bound H w k _).mpr ⟨x,rfl⟩)
  cases k with
  | num => exact ⟨⟨u,fun i h => (H.numbers _).mpr (l _ h)⟩,r⟩
  | real => exact ⟨⟨u,fun i h => (w i).mp (l _ h)⟩,r⟩

theorem transfer {Q : Declared.Order} (h : Arithmetic.derives (Tagged.T 0) Q)
    (H : HeadData V) (w : AllReals V d) : Holds H Q := by
  letI : Nonempty U := ⟨H.omega⟩
  have b := numeric H
  have q := (Arithmetic.WO_iff b Q).mpr
    ((Arithmetic.level_WO _ _).mp h (view H) b (zero_iff.mpr (low H w)))
  rw [reals] at q
  exact (valid_wo H Q).mp ((Bare.valid_translation H _).mpr q)

theorem low_to_tw (Q : Declared.Order) (h : Arithmetic.derives (Tagged.T 0) Q) :
    proves RealGap.tw Q := by
  apply (Bare.proof_iff (fun _ a => pure_tw a) _).mpr
  intro U _ V m
  obtain ⟨M,_,s⟩ := models_tw.mp m
  obtain ⟨d,g⟩ := old_real_set M.toHeadData
  exact (valid_wo M.toHeadData _).mpr (transfer h M.toHeadData ((old_real_iff _ g).mp s))

theorem low_pto : Fragments.size Arithmetic.convention (Tagged.T 0) ≤ pto RealGap.tw :=
  Fragments.upper _ (fun Q h => otp_le (low_to_tw Q h))

#print axioms tests
#print axioms bounded_low
#print axioms low
#print axioms transfer
#print axioms low_to_tw
#print axioms low_pto
end GapStudy.Joint
