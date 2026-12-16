import Station.Compose

/-! A strong movement acts on all marked data already available at
the source. Its definition is well-founded on the physical position
of the first ordinary row. This is independent of ordinal height. -/
namespace GapStudy.Station
open GapStudy.Refutation Refutation.Lineage
variable {m : ℕ} {a b c : Mark m}

def Earlier (a b : Mark m) := (lineages m).Prev a b
def Connection (g : Move a b) :=
  (a=b ∧ ∀ x, Earlier x a → g.act x=x) ∨ (Mark.prev a b ∧ Arc m g)

namespace Connection
variable {f : Move a b} {g : Move b c}
theorem refl (a : Mark m) : Connection (Change.ident a) := .inl ⟨rfl,fun _ _ => rfl⟩

theorem compose (h : Connection f) (k : Connection g) : Connection (f.thenDo g) := by
  rcases h with ⟨rfl,t⟩|⟨v,h⟩
  · rcases k with ⟨rfl,u⟩|⟨w,k⟩
    · exact .inl ⟨rfl,fun _ l => (congrArg g.act (t _ l)).trans (u _ l)⟩
    exact .inr ⟨w,k.eq (fun x l => congrArg g.act (t x l).symm)⟩
  rcases k with ⟨rfl,u⟩|⟨w,k⟩
  · exact .inr ⟨v,h.eq (fun _ l => (u _ (f.prev l)).symm)⟩
  exact .inr ⟨Mark.prev_prev v w,h.comp k le_rfl⟩

theorem next (h : Connection f) {s} (k : Arc s g) : Arc s (f.thenDo g) := by
  rcases h with ⟨rfl,t⟩|⟨v,h⟩
  · exact k.eq (fun x l => congrArg g.act (t x l).symm)
  exact (h.lower k.grade).comp k le_rfl
end Connection

def Align (f : Move a b) := ∀ x, ∀ e : Earlier x a, ∀ d : Move x a, Arc m d →
  ∃ t : Move (f.act x) b, Arc m t ∧ ((f.sub e).thenDo t).agrees (d.thenDo f)

theorem Arc.align {f : Move a b} (p : Arc m f) : Align f := by
  intro x e d h
  rcases prev_or.mp e with u|l
  · have z := p.early x u
    have t : ∃ g : Move (f.act x) b, Arc m g ∧
        ∀ y, Earlier y x → g.act y=(d.thenDo f).act y := by
      generalize f.act x = r at z ⊢
      subst r
      exact ⟨_,h.comp p le_rfl,fun _ _ => rfl⟩
    obtain ⟨g,v,k⟩ := t
    refine ⟨g,v,fun y cy => ?_⟩
    have j : Mark.prev y a := by
      rcases prev_or.mp cy with e|e
      · exact Mark.prev_prev e u
      exact Mark.same_prev e u
    exact (congrArg g.act (p.early y j)).trans (k y cy)
  refine ⟨_,h.change_segment p le_rfl l,fun y v => ?_⟩
  exact congrArg f.act (h.same l _ v).symm

structure Geometry (m : ℕ) where
  W : Type
  atM : W → Mark m
  pay : W → ℕ
  height : W → Ordinal.{0}
  row : W → ℕ
  stored : W → W → Prop
  past ⦃u w⦄ : stored u w → row u < row w

namespace Geometry
variable (G : Geometry m)

abbrev Step (w v : G.W) := Move (G.atM w) (G.atM v)
abbrev Smaller (u w : G.W) := G.row u < G.row w
abbrev Rec (w : G.W) := ∀ u, G.Smaller u w → ∀ v, G.Step u v → Prop

def Handles (w v : G.W) (r : G.Rec w) (f : Move a (G.atM v)) :=
  ∀ ⦃u⦄ (p : G.stored u w), ∀ ⦃o y⦄, (o=G.atM u ∨ Earlier o (G.atM u)) →
    Earlier y a → ∀ l : Move o y, Connection l →
    ∃ z, ∃ g : G.Step u z, r u (G.past p) z g ∧ G.pay u ≤ G.pay z ∧ G.stored z v ∧
      ∃ l' : Move (g.act o) (f.act y), Connection l' ∧
        ∀ x, Earlier x o → l'.act (g.act x)=f.act (l.act x)

def Keeps (s : ℕ) (w v : G.W) (r : G.Rec w) (f : G.Step w v) :=
  ∀ ⦃j⦄, j<s → ∀ ⦃u⦄ (p : G.stored u w) (l : G.Step u w), Arc j l →
    ∃ z, ∃ g : G.Step u z, r u (G.past p) z g ∧ G.pay u ≤ G.pay z ∧ G.stored z v ∧
      ∃ l' : G.Step z v, Arc j l' ∧ (g.thenDo l').agrees (l.thenDo f)

structure Can (w v : G.W) (r : G.Rec w) (f : G.Step w v) : Prop where
  falls : G.height v ≤ G.height w
  head : f.act (G.atM w)=G.atM v
  align : Align f
  marks : G.Handles w v r f
  keeps : G.Keeps (m+1) w v r f

theorem wf : WellFounded G.Smaller := InvImage.wf G.row Nat.lt_wfRel.wf

def Strong (w : G.W) : ∀ v, G.Step w v → Prop :=
  G.wf.fix (C:=fun w => ∀ v, G.Step w v → Prop) (fun w r v => G.Can w v r) w

def recs (w : G.W) : G.Rec w := fun u _ => G.Strong u

theorem strong {w v : G.W} {f : G.Step w v} :
    G.Strong w v f ↔ G.Can w v (G.recs w) f := by
  unfold Strong
  rw [WellFounded.fix_eq]
  exact Iff.rfl

end Geometry
end GapStudy.Station
