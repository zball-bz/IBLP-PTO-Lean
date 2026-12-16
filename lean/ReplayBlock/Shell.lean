import ReplayBlock.Order

/-! A single copy map acts on every path with the same initial
part through the source station. A saved branch may leave the
current path immediately after its own origin. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 Refutation Refutation.Lineage
variable {m j : ℕ} {x y z : Mark m} {p q r w : Position m}

abbrev Rename (m : ℕ) := Mark m → Mark m
variable {φ : Rename m}

structure Covers (φ : Rename m) (x : Mark m) : Prop where
  mark ⦃y : Mark m⦄ : Prior y x → ∀ ⦃i : Bool⦄ ⦃z : Mark m⦄, (lineages m).prior i z y →
    (lineages m).prior i (φ z) (φ y)
  arrow ⦃y : Mark m⦄ : Prior y x → ∀ ⦃j : ℕ⦄ ⦃z : Mark m⦄ (d : Move z y), Arc j d →
    ∃ e : Move (φ z) (φ y), Arc j e ∧ ∀ i, Earlier i z → e.act (φ i)=φ (d.act i)

namespace Covers
variable (h : Covers φ x)
include h

theorem link (e : Prior y x) {d : Move z y} (l : Connection d) :
    ∃ f : Move (φ z) (φ y), Connection f ∧ ∀ t, Earlier t z → f.act (φ t) = φ (d.act t) := by
  rcases l with ⟨rfl,k⟩|⟨p,a⟩
  · exact ⟨Change.ident _,Connection.refl _,fun i t => congrArg φ (k i t).symm⟩
  obtain ⟨f,b,r⟩ := h.arrow e _ a
  exact ⟨f,.inr ⟨h.mark e (i:=false) p,b⟩,r⟩

omit h in
def asMove (h : Covers φ x) (t : φ x=y) : Move x y where
  act := φ
  prior := by
    subst y
    exact fun _ _ a => h.mark (.inl rfl) a
  inside _ e := h.mark (.inr e)

theorem align (e : φ x=y) : Align (h.asMove e) := by
  subst y
  intro z _ d a
  exact h.arrow (.inl rfl) d a
end Covers

structure Host (w : Position m) (x : Mark m) (p : Position m) : Prop where
  small : p.Stored w
  uses : Prior x p.loc

theorem Host.down (h : Host w x q) (a : p.Stored q) (z : Prior x p.loc) :
    Host w x p := ⟨a.trans h.small,z⟩

structure Clone (w : Position m) (x : Mark m) (φ : Rename m) (k : Block)
    (p q : Position m) : Prop where
  output : q.X = AtBlock.out k
  acts : Covers φ p.loc
  loc : φ p.loc = q.loc
  enough : p.n ≤ q.n
  high : k.P≤p.last
  last : q.last=k.φ p.last
  first : Earlier x p.loc → q.first=k.φ p.first
  after : w.first ≤ q.first

namespace Clone
variable {k : Block} {t : Position m}

def action (a : Clone w x φ k p q) : Move p.loc q.loc := a.acts.asMove a.loc

theorem smaller (a : Clone w x φ k p q) (b : Clone w x φ k r t)
    (h : AtBlock k) (e : r.Stored p) (u : Earlier x p.loc) : t.Stored q := by
  have l : k.φ r.last < k.φ p.first :=
    YNext.Exact.blocks_ordered h b.high e.place (Nat.zero_le _)
  have eq := b.output.trans a.output.symm
  exact ⟨(congrArg IBLP.Shift.R eq).ge,by rw [b.last,a.first u];exact l,
    by rw [←eq]; exact SameRows.refl t.limit⟩

end Clone

structure Package (w : Position m) (x : Mark m) (φ : Rename m) (k : Block) : Prop where
  block : AtBlock k
  go : IBLP.Shift.R (AtBlock.out k) < IBLP.Shift.R w.X
  before : SameRows w.X (AtBlock.out k) (w.first-1)
  partialMap : ∀ z, Earlier z x → ∃ f : Move z (φ z), Connection f ∧
    ∀ t, Earlier t z → f.act t=φ t
  copy : ∀ p, Host w x p → ∃ q, Clone w x φ k p q

namespace Package
variable {k : Block} (d : Package w x φ k)
include d

theorem rank (a : Clone w x φ k p q) : IBLP.Shift.R q.X < IBLP.Shift.R w.X :=
  (congrArg IBLP.Shift.R a.output).trans_lt d.go

theorem stays (a : Clone w x φ k p q) : (Position.geo m).Retained w q :=
  Position.keep _ _ (d.rank a).le a.after (by rw [a.output];exact d.before)

end Package
end GapStudy.Station
