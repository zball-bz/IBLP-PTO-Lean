import YNext.MomentOrder
/-! Finite coordinate comparisons in the local formula language. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}


def ReadFin (B : Case n) (Γ : Set (Y→B.U)) (x : Y→Fin m) :=
  ∀ i, Def B.H Γ (fun z => x z=i)

theorem ReadFin.fixed (i : Fin m) : ReadFin B Γ (fun _ => i) := fun _ => Def.constProp _ _

theorem ReadFin.cut (h : ReadFin B Γ r) {P : Y→Fin m→Prop}
    (p : ∀ i, Def B.H Γ (fun z => P z i)) : Def B.H Γ (fun z => P z (r z)) :=
  (Def.any B.H (p:=fun i z => r z=i ∧ P z i) (fun i => (h i).and (p i))).congr
    (fun _ => by simp)

theorem ReadFin.test (h : ReadFin B Γ r) (p : ReadFin B Γ t) (P : Fin m→Fin m→Prop) :
    Def B.H Γ (fun z => P (r z) (t z)) :=
  h.cut (P:=fun z i => P i (t z))
    (fun i => p.cut (P:=fun _ j => P i j) fun _ => Def.constProp _ _)

theorem view_band (h : Seen B Γ τ) : ReadFin B Γ (fun z => (τ z).band) := h.band

theorem view_slot (h : Seen B Γ τ) : ReadFin B Γ (fun z => (τ z).slot) := h.phase

theorem eqFin (p : ReadFin B Γ r) (q : ReadFin B Γ t) : Def B.H Γ (fun z => r z=t z) :=
  p.test q Eq
theorem neFin (p : ReadFin B Γ r) (q : ReadFin B Γ t) : Def B.H Γ (fun z => r z≠t z) :=
  p.test q Ne
theorem ltFin (p : ReadFin B Γ r) (q : ReadFin B Γ t) : Def B.H Γ (fun z => r z<t z) :=
  p.test q LT.lt
theorem leFin (p : ReadFin B Γ r) (q : ReadFin B Γ t) : Def B.H Γ (fun z => r z≤t z) :=
  p.test q LE.le

def NextBand (i j : Fin m) := i.val+1=j.val
theorem view_NextBand (p : ReadFin B Γ r) (q : ReadFin B Γ t) :
    Def B.H Γ (fun z => NextBand (r z) (t z)) := p.test q _

theorem neTime (p : Seen B Γ τ) (q : Seen B Γ σ) : Def B.H Γ (fun z => τ z≠σ z) :=
  (same p q).neg
theorem ltTime (p : Seen B Γ τ) (q : Seen B Γ σ) : Def B.H Γ (fun z => τ z<σ z) :=
  p.before q
theorem leTime (p : Seen B Γ τ) (q : Seen B Γ σ) : Def B.H Γ (fun z => τ z≤σ z) :=
  (ltTime q p).neg.congr (fun _ => not_lt)

theorem nadd (p : Number B Γ x) (q : Number B Γ y) :
    Number B Γ (fun z => Arith.addition B.A (x z) (y z)) :=
  binary (F:=Arith.addition) (fun _ _ _ h l => Arith.Moves.add_def h l) p q

theorem nsub (p : Number B Γ x) (q : Number B Γ y) :
    Number B Γ (fun z => Arith.subtract B.A (x z) (y z)) :=
  binary (F:=Arith.subtract) (fun _ _ _ h l => Arith.Moves.sub_def h l) p q

end
end YNext.Inside.Language

namespace YNext.Inside.Case
open GapStudy.ThreeSort.Local
noncomputable section
variable {n : ℕ}
scoped instance sum (B : Case n) : CommSemiring B.N := Arith.Moves.numSemiring B.A
scoped instance sub (B : Case n) : Sub B.N := Arith.Moves.numSub B.A
scoped instance ordered (B : Case n) : IsStrictOrderedRing B.N := Arith.Moves.numStrict B.A
scoped instance canon (B : Case n) : CanonicallyOrderedAdd B.N := Arith.Moves.numCanon B.A
scoped instance ordSub (B : Case n) : OrderedSub B.N := Arith.Moves.numOrderedSub B.A
scoped instance char0 (B : Case n) : CharZero B.N := Arith.Moves.numCharZero B.A
end
end YNext.Inside.Case
