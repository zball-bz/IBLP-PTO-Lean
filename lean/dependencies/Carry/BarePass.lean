/-
Some proof steps adapted from Gap/HistoryAbsolute in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareOne
import OneYTruth.BareGap.Plan
import OneYTruth.Gap.HistoryWindow

/-! A certificate for the strict initial segment of a block grid.
These are the same triples and order as in the published cutoff. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r t u v w x y z : U}


variable {W : Type} {T : ℕ → W → W → Prop}

def ChartAt (V : ℕ → U → U → Prop) (a i j t g : U) :=
  Head.Ord V t ∧
  (∀ p, Mem V p g → ∃ h k r, Address V a i j h k ∧ Mem V r t ∧ Index.Triple V p h k r) ∧
  (∀ h k, Address V a i j h k → ∃ r, Index.Row V g h k r) ∧
  Index.Onto V t g ∧ Index.Compare V g

theorem asPrefix : Prefix V a i j t ↔ ∃ g, ChartAt V a i j t g :=
  ⟨fun ⟨o,g,p⟩ => ⟨g,o,p⟩,fun ⟨g,o,p⟩ => ⟨o,g,p⟩⟩

def block {g : U} (e : ChartAt V H.height i j t g) : Endpoint.Block H i j t :=
  ⟨g,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2⟩

namespace Passing
variable (B : Parse.Passage V T) {g : U}

theorem bef (i j h k : U) :
    Index.Before V i j h k ↔ Index.Before T (B.e i) (B.e j) (B.e h) (B.e k) :=
  or_congr (B.mem _ _) (and_congr B.e.injective.eq_iff.symm (B.mem _ _))

theorem addr (a i j h k : U) :
    Address V a i j h k ↔ Address T (B.e a) (B.e i) (B.e j) (B.e h) (B.e k) :=
  and_congr (B.mem _ _) (bef B _ _ _ _)

theorem triple (z i j r : U) :
    Index.Triple V z i j r ↔ Index.Triple T (B.e z) (B.e i) (B.e j) (B.e r) := by
  constructor
  · rintro ⟨p,h,f⟩
    exact ⟨_,(B.pair _ _ _).mp h,(B.pair _ _ _).mp f⟩
  rintro ⟨p,h,f⟩
  obtain ⟨p,rfl⟩ := (B.coords f).1
  exact ⟨_,(B.pair _ _ _).mpr h,(B.pair _ _ _).mpr f⟩

theorem row (g i j r : U) :
    Index.Row V g i j r ↔ Index.Row T (B.e g) (B.e i) (B.e j) (B.e r) := by
  constructor
  · rintro ⟨p,h,f⟩
    exact ⟨_,(B.mem _ _).mp h,(triple B _ _ _ _).mp f⟩
  rintro ⟨p,h,f⟩
  obtain ⟨p,rfl⟩ := B.down _ _ h
  exact ⟨_,(B.mem _ _).mpr h,(triple B _ _ _ _).mpr f⟩

theorem coords {v w y : W} (h : Index.Triple T (B.e z) v w y) :
    (∃ i, B.e i=v) ∧ (∃ j, B.e j=w) ∧ (∃ r, B.e r=y) := by
  obtain ⟨p,m,q⟩ := h
  obtain ⟨⟨p,rfl⟩,s⟩ := B.coords q
  exact ⟨(B.coords m).1,(B.coords m).2,s⟩

theorem read {v w y : W} (h : Index.Row T (B.e g) v w y) :
    (∃ i, B.e i=v) ∧ (∃ j, B.e j=w) ∧ (∃ r, B.e r=y) := by
  obtain ⟨z,m,q⟩ := h
  obtain ⟨z,rfl⟩ := B.down _ _ m
  exact coords B q

theorem code (a i j t g : U) :
    ChartAt V a i j t g ↔ ChartAt T (B.e a) (B.e i) (B.e j) (B.e t) (B.e g) := by
  constructor
  · rintro ⟨o,c,f,r,s⟩
    refine ⟨(B.ordinal _).mp o,?_,?_,?_,?_⟩
    · intro p m
      obtain ⟨p,rfl⟩ := B.down _ _ m
      obtain ⟨x,y,z,h,l,q⟩ := c p ((B.mem _ _).mpr m)
      exact ⟨_,_,_,(addr B _ _ _ _ _).mp h,(B.mem _ _).mp l,(triple B _ _ _ _).mp q⟩
    · intro u v h
      have e : ∃ x, B.e x=u := h.2.elim (B.down _ _) fun a => ⟨i,a.1.symm⟩
      obtain ⟨u,rfl⟩ := e
      obtain ⟨v,rfl⟩ := B.down _ _ h.1
      obtain ⟨z,l⟩ := f _ _ ((addr B _ _ _ _ _).mpr h)
      exact ⟨_,(row B _ _ _ _).mp l⟩
    · intro z l
      obtain ⟨z,rfl⟩ := B.down _ _ l
      obtain ⟨u,v,h⟩ := r _ ((B.mem _ _).mpr l)
      exact ⟨_,_,(row B _ _ _ _).mp h⟩
    intro u v x h e w y k
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨x,rfl⟩⟩ := read B h
    obtain ⟨⟨e,rfl⟩,⟨w,rfl⟩,⟨y,rfl⟩⟩ := read B k
    rw [B.e.injective.eq_iff,B.e.injective.eq_iff,B.e.injective.eq_iff,←B.mem,←bef B]
    exact s _ _ _ ((row B _ _ _ _).mpr h) _ _ _ ((row B _ _ _ _).mpr k)
  rintro ⟨o,c,f,r,s⟩
  refine ⟨(B.ordinal _).mpr o,?_,?_,?_,?_⟩
  · intro p m
    obtain ⟨x,y,z,h,l,q⟩ := c _ ((B.mem _ _).mp m)
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ := coords B q
    exact ⟨_,_,_,(addr B _ _ _ _ _).mpr h,(B.mem _ _).mpr l,(triple B _ _ _ _).mpr q⟩
  · intro u v h
    obtain ⟨z,m⟩ := f _ _ ((addr B _ _ _ _ _).mp h)
    obtain ⟨z,rfl⟩ := (read B m).2.2
    exact ⟨_,(row B _ _ _ _).mpr m⟩
  · intro z l
    obtain ⟨u,v,h⟩ := r _ ((B.mem _ _).mp l)
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,_⟩ := read B h
    exact ⟨_,_,(row B _ _ _ _).mpr h⟩
  intro u v x h e w y k
  have m := s _ _ _ ((row B _ _ _ _).mp h) _ _ _ ((row B _ _ _ _).mp k)
  rw [B.e.injective.eq_iff,B.e.injective.eq_iff,B.e.injective.eq_iff,←B.mem,←bef B] at m
  exact m

end Passing
#print axioms Passing.code
end OmegaY.PTO.Gap.Thin.Bare.Reglue
