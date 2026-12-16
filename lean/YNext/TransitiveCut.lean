import YNext.ObjectChoice

/-! Obtain a transitive bounded set of names. Numerical coordinates
are fixed, and its ordinals are an exact genuine initial segment.
The key extra requests select one old listing and evaluate that
listing at all internal natural numbers. -/
namespace YNext.Inside.Hull
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HullClosure (Cut label Resources)
open Clock (Stage mark Ord brim)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}

open HullCatalog (Value value_def all_covered value_unique)
open HullTriangle (exOld allOld exOrd allOrd)
open HeadClock (obj)
open Clock (slot)
variable {δ : Gate B} {u v w : B.O}


def enc (B : Case n) : Request B where
  holds i _ j := Value B.H j (obj B.H i)
  defined := fun _ _ i _ j h _ k => value_def (i:=j) (z:=obj B.H ∘ i) k h

def dec (B : Case n) : Request B where
  holds i _ j := Value B.H i (obj B.H j)
  defined := fun _ _ i _ j h _ k => value_def (i:=i) (z:=obj B.H ∘ j) h k

def list (B : Case n) : Query B where
  holds a _ f := Graph.Surj B.rel f B.ω a
  defined := by
    intro Y Γ x _ z h _ k
    refine (HullCatalog.on_def B.H (x:=z) (y:=fun _ => B.ω) k (.const _)).and ?_
    refine allOld B.H ?_
    intro Z Δ π m t l
    refine (Def.mem l (m.term h)).iff (exOld B.H ?_)
    intro J Θ ρ f u p
    exact HullTriangle.entry_old_def (H:=B.H) (x:=u) (y:=t ∘ ρ) (z:=z ∘ π ∘ ρ)
      ((m.trans f).term k) p (f.term l)

def entry (B : Case n) : Query B where
  holds f x y := Graph.Entry B.rel f x y
  defined := fun _ _ f x y h k p =>
    HullTriangle.entry_old_def (H:=B.H) (x:=x) (y:=y) (z:=f) h k p

def pair (B : Case n) : Query B where
  holds x y z := Graph.Pair B.rel z x y
  defined := fun _ _ x y z h k p =>
    HullTriangle.pair_old_def (H:=B.H) (x:=x) (y:=y) (z:=z) p h k

structure Core (δ : Gate B) : Prop where
  inOrd : Closed (enc B) δ
  outOrd : Closed (dec B) δ
  enum : (list B).Admits δ
  apply : (entry B).Admits δ
  couple : (pair B).Admits δ

namespace Core
variable (h : Core δ)
include h

theorem ordinal (x : Stage B) : Low δ (obj B.H x) ↔ x<asStage δ := by
  constructor
  · rintro ⟨i,p,q⟩
    obtain ⟨j,l,r⟩ := h.outOrd i p i p ⟨x,q⟩
    exact (HeadClock.obj_inj B.H (value_unique q r)).symm ▸ l
  intro p
  exact h.inOrd x p x p (cover _)

theorem num (x : B.N) : Low δ (B.number x) := by
  apply (h.ordinal (HeadClock.cast B.H x)).mpr
  exact (HeadClock.num_lt_omega B.H x).trans
    (show HeadClock.omega B.H<asStage δ from δ.property.1)

theorem trans (a : Low δ v) (b : Mem B.rel u v) : Low δ u := by
  have q := B.M.hc B.ω ((B.H.nameOmega _).mpr rfl) v ⟨_,b⟩
  obtain ⟨f,m,l⟩ := h.enum _ _ a a q
  change Graph.Surj B.rel f B.ω v at l
  obtain ⟨i,e⟩ := (l.2 _).mp b
  have n := l.1.domain e
  obtain ⟨y,rfl⟩ := NatPlus.numbers B.H i n
  obtain ⟨z,p,t⟩ := h.apply _ _ m (h.num y) ⟨_,e⟩
  obtain ⟨w,_,s⟩ := l.1.2 _ n
  exact (show z=u from (s _ t).trans (s _ e).symm) ▸ p

theorem join (a : Low δ u) (b : Low δ v) (p : Graph.Pair B.rel w u v) : Low δ w := by
  obtain ⟨z,l,e⟩ := h.couple _ _ a b ⟨_,p⟩
  exact Image.pair_unique B.H.model e p ▸ l

theorem lowers (a : Low δ u) (t : Graph.Entry B.rel u v w) : Low δ v ∧ Low δ w := by
  obtain ⟨z,m,g⟩ := t
  obtain ⟨_,r,_,b,e⟩ := g
  have d := h.trans (h.trans a m) ((e _).mpr (.inr rfl))
  exact ⟨h.trans d ((b _).mpr (.inl rfl)),h.trans d ((b _).mpr (.inr rfl))⟩

end Core

theorem sealed {I : Type} [Fintype I] (Q : I→Query B) (x : Stage B) :
    ∃ δ : Gate B, x<asStage δ ∧ Core δ ∧ ∀ i, (Q i).Admits δ := by
  let R : Fin 5 ⊕ I→Request B :=
    Sum.elim ![enc B,dec B,(list B).names,(entry B).names,(pair B).names] (fun i => (Q i).names)
  obtain ⟨δ,l,v⟩ := close_all R x
  exact ⟨δ,l,⟨v (.inl 0),v (.inl 1),(list B).accepts (v (.inl 2)),
    (entry B).accepts (v (.inl 3)),(pair B).accepts (v (.inl 4))⟩,
    fun i => (Q i).accepts (v (.inr i))⟩

#print axioms Core.trans
#print axioms sealed
end
end YNext.Inside.Hull
