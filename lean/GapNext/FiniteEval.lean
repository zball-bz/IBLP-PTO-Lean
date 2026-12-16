import GapNext.FiniteView

/-! Recover selection over a set-sized substructure by induction on a pure membership formula. No satisfaction relation is a parameter of the finite basis. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables
variable {W : Type} {T : ℕ → W → W → Prop}
    {σ : ℕ → U → W} {ζ : ℕ → W → Prop} {φ ψ : Formula}

theorem Filter.iff {P Q : U → Prop} (m : Filter V a P)
    (h : ∀ x, Mem V x a → (P x ↔ Q x)) : Filter V a Q := by
  obtain ⟨d,z⟩ := m
  exact ⟨d,fun x => (z x).trans (and_congr_right (h x))⟩

theorem Filter.neg {P : U → Prop} (A : Algebra V) (m : Filter V a P) :
    Filter V a (fun x => ¬P x) := by
  obtain ⟨d,z⟩ := m
  exact (A.minus _ d).iff fun x l => not_congr ((z x).trans (and_iff_right l))

theorem Filter.and {P Q : U → Prop} (A : Algebra V) (m : Filter V a P) (n : Filter V a Q) :
    Filter V a (fun x => P x ∧ Q x) := by
  obtain ⟨d,p⟩ := m
  obtain ⟨e,q⟩ := n
  obtain ⟨r,t⟩ := A.meet d e
  exact ⟨r,fun x => by simp only [t,p,q];tauto⟩

namespace Fragment
variable (F : Fragment V b T) (A : Algebra V)

def Selection (φ : Formula) (ζ : ℕ → W → Prop) :=
  ∀ {a σ}, F.Ctx a σ → Filter V a (fun x => φ.Real T (fun _ => True) (fun i => σ i x) ζ)

include A

theorem equal (i j : ℕ) : F.Selection (.eq i j) ζ := by
  intro a σ c
  apply (Algebra.relation (i:=i) (j:=j) c Eq A.equal).iff
  exact fun _ _ => F.emb.injective.eq_iff

theorem belongs (i j : ℕ) : F.Selection (bel i j) ζ := by
  intro a σ c
  apply (Algebra.relation (i:=i) (j:=j) c (Mem V) A.belongs).iff
  exact fun _ _ => (F.faithful _ _).symm

theorem both (p : F.Selection φ ζ) (q : F.Selection ψ ζ) : F.Selection (.and φ ψ) ζ := by
  intro a σ c
  exact Filter.and A (p c) (q c)

variable [Nonempty W]
theorem exists' (i : ℕ) (p : F.Selection φ ζ) : F.Selection (.ex i φ) ζ := by
  intro a σ c
  obtain ⟨d,w⟩ := A.cross a b
  obtain ⟨g,h⟩ := p (F.lift A c i w)
  apply (A.proj a b g).iff
  intro x v
  constructor
  · rintro ⟨y,m,z,r,t⟩
    obtain ⟨w',rfl⟩ := F.all _ m
    have f := ((h z).mp r).2
    simp only [F.bound t i] at f
    exact ⟨_,f⟩
  rintro ⟨y,e⟩
  obtain ⟨z,r,t⟩ := A.pair_mem w v (F.within y)
  exact ⟨_,F.within y,z,(h z).mpr ⟨r,by simpa only [F.bound t i] using e⟩,t⟩

theorem select (p : Matrix false φ) (ζ : ℕ → W → Prop) : F.Selection φ ζ := by
  induction p with
  | eq i j => exact F.equal A i j
  | mem i j => exact F.belongs A i j
  | both _ _ ih jh => exact F.both A ih jh
  | neg _ ih => exact fun h => Filter.neg A (ih h)
  | exists' i _ _ ih => exact F.exists' A i ih
  | bd i j _ _ ih => exact F.exists' A i (F.both A (F.belongs A i j) ih)

#print axioms select
end Fragment
end Tables
end GapStudy.GapNext.Ceiling
