import Stamps.Mask

/-! Geometrical form of the return laws. A point denotes a path
through a station's ordinary rows. A position has, in addition, a
physical diagram and a specified number of spare stations. -/
namespace GapStudy.Refutation
open Scale Lineage
variable {C : Scale} {T : Lineage}

structure Atlas (C : Scale) (T : Lineage) (m : ℕ) where
  clock : Clock C
  key : C.G.W → T.A
  send ⦃w v⦄ : C.G.Hom w v → T.Change (key w) (key v)
  unit (w) : (send (C.G.unit w)).agrees (Change.ident _)
  comp ⦃w v u⦄ (f : C.G.Hom w v) (g : C.G.Hom v u) :
    (send (C.G.comp f g)).agrees ((send f).thenDo (send g))
  point ⦃w v⦄ (f : C.G.Hom w v) : (send f).act (key w) = key v
  arc (s : ℕ) ⦃a b⦄ : T.Change a b → Prop
  weaken ⦃s t a b⦄ {f : T.Change a b} : arc s f → t ≤ s → arc t f
  local_id ⦃s a b⦄ {f : T.Change a b} : ∀ h : T.Here a b, arc s f → f.agrees (inc h)
  earlier_id ⦃s a b⦄ {f : T.Change a b} : T.Old a b → arc s f →
    ∀ ⦃z⦄, T.Old z a → f.act z = z
  stored : C.G.W → C.G.W → Prop

namespace Atlas
variable {m : ℕ} (D : Atlas C T m) {a b c : T.A} {w v u : C.G.W}

/-- A retained origin is either the current mark or connected to it
by a full vertical arrow. -/
def Link (f : T.Change a b) :=
  (a=b ∧ ∀ x, T.Prev x a → f.act x=x) ∨ (T.Old a b ∧ D.arc m f)

theorem link_id (a : T.A) : D.Link (Change.ident a) := .inl ⟨rfl,fun _ _ => rfl⟩

theorem link_old {f : T.Change a b} (t : D.Link f) {z} (h : T.Old z a) : f.act z=z := by
  rcases t with t|t
  · exact t.2 _ (ahead h)
  exact D.earlier_id t.1 t.2 h

/-- The old saved route is shared up to the origin. The map g is
specified on a cut in the caller, never on data to its right. -/
def Marks (w v : C.G.W) (g : T.Change a (D.key v)) : Prop :=
  D.clock.height v ≤ D.clock.height w ∧
  ∀ ⦃u⦄, D.stored u w → ∀ ⦃o y⦄, (o = D.key u ∨ T.Prev o (D.key u)) →
    T.Prev y a → ∀ l : T.Change o y, D.Link l →
    ∃ z, ∃ f : C.G.Hom u z, C.pay u ≤ C.pay z ∧ D.stored z v ∧
      ∃ l' : T.Change ((D.send f).act o) (g.act y), D.Link l' ∧
        ∀ x, T.Prev x o → l'.act ((D.send f).act x) = g.act (l.act x)

structure Access (s : ℕ) (w v : C.G.W) (g : T.Change (D.key w) (D.key v)) : Prop where
  marks : D.Marks w v g
  earlier ⦃j : ℕ⦄ : j < s → ∀ ⦃u⦄, D.stored u w →
    ∀ l : T.Change (D.key u) (D.key w), D.arc j l →
    ∃ z, ∃ f : C.G.Hom u z, C.pay u ≤ C.pay z ∧ D.stored z v ∧
      ∃ l' : T.Change (D.key z) (D.key v), D.arc j l' ∧
        ((D.send f).thenDo l').agrees (l.thenDo g)

def Head (s : ℕ) (u w : C.G.W) (f : T.Change (D.key u) (D.key w)) :=
  ∃ v, ∃ k : C.G.Hom u v, C.pay u ≤ C.pay v ∧ D.clock.height v < D.clock.height w ∧
    ∃ g : T.Change (D.key w) (D.key v), D.Access s w v g ∧
      (D.send k).agrees (f.thenDo g)

def Main (u w : C.G.W) {o y : T.A} (c : T.Change o (D.key u)) (l : T.Change o y)
    (d : T.Change y (D.key w)) :=
  ∃ v, ∃ k : C.G.Hom u v, C.pay u ≤ C.pay v ∧ D.clock.height v < D.clock.height w ∧
    ∃ g : T.Change (D.key w) (D.key v), D.Access m w v g ∧
      (c.thenDo (D.send k)).agrees ((l.thenDo d).thenDo g)

def GateReturn (u w : C.G.W) {o y : T.A} (l : T.Change o y) :=
  ∃ v, ∃ k : C.G.Hom u v, C.pay u ≤ C.pay v ∧ D.clock.height v < D.clock.height w ∧
    ∃ g : T.Change y (D.key v), D.Marks w v g ∧
      ∀ x, T.Prev x o → (D.send k).act x=g.act (l.act x)

structure Operations : Prop where
  maps ⦃w v : C.G.W⦄ (f : C.G.Hom w v) : D.Access (m+1) w v (D.send f)
  auth ⦃w v : C.G.W⦄ (f : C.G.Hom w v) ⦃x : T.A⦄ (e : T.Prev x (D.key w))
    (d : T.Change x (D.key w)) : D.arc m d →
    ∃ t : T.Change ((D.send f).act x) (D.key v), D.arc m t ∧
      (((D.send f).sub e).thenDo t).agrees (d.thenDo (D.send f))
  horizontal : ∀ s, ∃ k, ∀ w, k ≤ C.pay w →
    ∃ u, ∃ _f : C.G.Hom w u, s ≤ C.pay u ∧ ∃ v, ∃ g : C.G.Hom u v, s ≤ C.pay v ∧
      D.stored u v ∧ T.Here (D.key u) (D.key v) ∧ D.arc m (D.send g)
  vertical : ∀ s, ∃ k, ∀ w, k ≤ C.pay w →
    ∃ v, ∃ f : C.G.Hom w v, s ≤ C.pay v ∧ T.Old (D.key w) (D.key v) ∧ D.arc m (D.send f)
  call ⦃s : ℕ⦄ : s ≤ m → ∀ ⦃u w⦄, D.stored u w →
    ∀ f : T.Change (D.key u) (D.key w), D.arc s f → D.Head s u w f
  main ⦃u w : C.G.W⦄ : D.stored u w → ∀ ⦃i o y⦄, T.prior i o (D.key u) → T.prior i y (D.key w) →
    ∀ (c : T.Change o (D.key u)) (l : T.Change o y) (d : T.Change y (D.key w)),
       D.arc m c → D.Link l → D.arc m d → D.Main u w c l d
  gate ⦃u w : C.G.W⦄ : D.stored u w → ∀ ⦃o y⦄, (o=D.key u ∨ T.Here o (D.key u)) →
    T.Here y (D.key w) → ∀ l : T.Change o y, D.Link l → D.GateReturn u w l
  groups : ∀ s, ∃ d, ∀ w, d ≤ C.pay w → ∀ n : ℕ,
    ∃ v : ℕ → C.G.W, ∃ f : ∀ i, C.G.Hom w (v i), (∀ i, i ≤ n → s ≤ C.pay (v i)) ∧
      ∀ i, i<n → D.stored (v (i+1)) (v i) ∧ T.Here (D.key (v (i+1))) (D.key (v i)) ∧
        ∀ x, T.Old x (D.key w) → (D.send (f (i+1))).act x = (D.send (f i)).act x

end Atlas
end GapStudy.Refutation
