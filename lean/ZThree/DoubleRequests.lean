import ZThree.DoubleDemand

/-! A finite list of these requirements will be handled by
ordinary finite high reflection. Only after compactness do all
the rational indices and all the external formulas occur. -/
namespace GapStudy.ThreeSort.Double
open Function Tagged OneY.PairPTO.ACA.Second Formula
variable {U : Type} {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {σ : ℕ → U} {ζ : ℕ → U → Prop} {h : Sorted W}
    {s : Slots} {ρ : Env (model h)} {j n d r : ℕ} {g t : Option ℕ}
    {k : Kind} {p q : Front}

inductive Request (r : ℕ) where
  | has (i : ℚ)
  | inside (i j : ℚ) (l : i≤j)
  | accurate (i : ℚ) (p : Front) (l : small r p)
  | output (i j : ℚ) (l : i<j) (k : Kind) (p : Front)

namespace Request
variable {M L : Model}
noncomputable def ax : Request r → Formula
  | .has i => inhabAx i
  | .inside i j _ => nestedAx i j
  | .accurate i p _ => truthAx i p
  | .output i j _ k p => closeAx i j k p

def satisfied (M : Model) (S : ℚ → M.F → Prop) : Request r → Prop
  | .has i => ∃ x, S i x
  | .inside i j _ => ∀ x, S i x → S j x
  | .accurate i p _ => Accurate M (S i) p
  | .output i j _ k p => Closure M (S i) (S j) k p

theorem ax_iff (h : Sorted W) (ne : ∃ A, D A) (a : Request r) :
    Valid W D a.ax ↔ a.satisfied (model h) (layer h) := by
  cases a with
  | has => exact inhabAx_iff h ne _
  | inside => exact nestedAx_iff h ne _ _
  | accurate => exact truthAx_iff h ne _ _
  | output => exact closeAx_iff h ne _ _ _ _

theorem satisfies_iso {S : ℚ → M.F → Prop} {B : ℚ → L.F → Prop}
    (u : Iso M L) (a : Request r) (m : ∀ i x, B i (u.f x) ↔ S i x)
    (e : a.satisfied M S) : a.satisfied L B := by
  cases a with
  | has i =>
    obtain ⟨x,k⟩ := e
    exact ⟨u.f x,(m i x).mpr k⟩
  | inside i j l =>
    intro x t
    obtain ⟨y,rfl⟩ := u.f.surjective x
    exact (m j y).mpr (e y ((m i y).mp t))
  | accurate i p l =>
    intro η t
    obtain ⟨ρ,rfl⟩ := u.env_onto η
    have h := e ρ ((iso_fixed u (m i)).mp t)
    exact (iso_read u (m i) _ _).trans (h.trans (iso_read u (P':=whole L)
      (P:=whole M) (fun _ => Iff.rfl) _ _).symm)
  | output i j l k p =>
    intro η t
    obtain ⟨ρ,rfl⟩ := u.env_onto η
    exact (iso_finds u (m i) (m j) _ _ _).mpr (e ρ ((iso_fixed u (m i)).mp t))
end Request

def extraTheory (r : ℕ) : Set Formula :=
  {p | Shape p ∨ ∃ a : Request r, p=a.ax}

theorem extra_iff [Nonempty U] (ne : ∃ A, D A) :
    (∀ a ∈ extraTheory r, Valid W D a) ↔ ∃ h : Sorted W, Layers (model h) r (layer h) := by
  constructor
  · intro t
    have m := (shape_iff ne).mp fun p l => t p (.inl l)
    have b (a : Request r) := (a.ax_iff m ne).mp (t _ (.inr ⟨a,rfl⟩))
    exact ⟨m,fun i => b (.has i),fun i j l => b (.inside i j l),
      fun i p l => b (.accurate i p l),fun i j l k p => b (.output i j l k p)⟩
  rintro ⟨m,e⟩ p (a|⟨a,rfl⟩)
  · exact (shape_iff ne).mpr m p a
  apply (a.ax_iff m ne).mpr
  cases a with
  | has i => exact e.named i
  | inside _ _ l => exact e.nested l
  | accurate i p l => exact e.true_at i p l
  | output _ _ l k p => exact e.outputs l k p

#print axioms extra_iff
end GapStudy.ThreeSort.Double
