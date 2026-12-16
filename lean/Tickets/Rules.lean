import Tickets.Sorts

/-! The geometry is specified without reference to truth values.
A saved question need not be located on the current working path.
A move can keep the original place or replace it by a full copy. -/
namespace GapStudy.Refutation
open Scale
variable {C : Scale} {S : Supplies C} {H : Clock C}

structure Storage (S : Supplies C) (H : Clock C) where
  rights : Rights S
  basic ⦃w⦄ : S.Fact w → Prop
  saved ⦃u w⦄ : S.Request u → S.Fact w → Prop

namespace Storage
variable (B : Storage S H) {w v u z : C.G.W}

structure Carries (a : S.Fact w) (b : S.Fact v) : Prop where
  le : H.height v ≤ H.height w
  basic : B.basic a → B.basic b
  copy ⦃u : C.G.W⦄ (p : S.Request u) : B.saved p a →
    ∃ z, ∃ f : C.G.Hom u z, C.pay u ≤ C.pay z ∧ B.saved (p.map f) b

theorem same (a : S.Fact w) : B.Carries a a where
  le := le_rfl
  basic := id
  copy u p t := ⟨u,C.G.unit _,le_rfl,by rwa [Supplies.Request.map_id]⟩

theorem Carries.trans {B : Storage S H} {a : S.Fact w} {b : S.Fact v} {c : S.Fact u}
    (h : B.Carries a b) (t : B.Carries b c) : B.Carries a c where
  le := t.le.trans h.le
  basic := t.basic ∘ h.basic
  copy z p d := by
    obtain ⟨_,f,l,v⟩ := h.copy p d
    obtain ⟨_,g,r,k⟩ := t.copy _ v
    exact ⟨_,C.G.comp f g,l.trans r,by rwa [Supplies.Request.map_comp]⟩

def Lift (P : S.Fact w → Prop) (Q : S.Fact v → Prop) :=
  ∀ ⦃a b⦄, B.Carries a b → P a → Q b

/-- Resumption needs only the current challenge. An arrow from the
old saved position is full. Inputs may use a more restricted transport. -/
def Return (o : S.Request u) (q : S.Request w) :=
  ∃ z, ∃ f : C.G.Hom u z, C.pay u ≤ C.pay z ∧ H.height z < H.height w ∧
    ∀ (P : S.Fact w → Prop) (Q : S.Fact z → Prop), B.Lift P Q →
      B.rights.attack P q → B.rights.attack Q (o.map f)

structure Moves (m : ℕ) : Prop where
  pass ⦃w v : C.G.W⦄ (f : C.G.Hom w v) (a : S.Fact w) : B.Carries a (a.map f)
  exclusive ⦃w : C.G.W⦄ (q : S.Request w) : B.rights.allowed m q → ¬B.basic q.public
  resume ⦃u w : C.G.W⦄ (o : S.Request u) (q : S.Request w) :
    B.rights.allowed m q → B.saved o q.public → B.Return o q
  save (b : ℕ) : ∃ d, ∀ ⦃w : C.G.W⦄ (q : S.Request w), B.rights.allowed m q → d ≤ C.pay w →
    ∃ u, ∃ f : C.G.Hom w u, b ≤ C.pay u ∧ ∃ v, ∃ g : C.G.Hom w v,
      b ≤ C.pay v ∧ B.saved (q.map f) (q.public.map g)

end Storage
end GapStudy.Refutation
