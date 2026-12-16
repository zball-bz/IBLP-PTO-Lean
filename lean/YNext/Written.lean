import YNext.VerticalGraph

/-! A tag assignment to the actual original board, with the canonical
vertical relation at each hot exit. No new notion of path, supply,
or physical expansion is used. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n m : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}
open IBLP IBLP.WF030.Board IBLP.WF030.Block
variable {s t u : Board} {k₀ : Block} {g h : Graph}

variable {L K : ℕ→Tag r}

structure Written (s : Board) (L : ℕ→Tag r) : Prop where
  live : s.Live
  at_pos : ∀ i, s.on i → s.pos i=(L i).pt
  real : ∀ i, s.on i → (L i).real=true
  ceiling : ∀ i, s.on i → s.slot i≤1
  jump : ∀ i, s.on i → s.hot i → (L (s.e i)).owner.Before (L i).owner
  graph : ∀ i, s.on i → s.hot i →
    s.J i=graphOf (s.pos (s.e i)) (Tag.rise (L (s.e i)).owner (L i).owner)

namespace Written
variable (w : Written s L)
include w

theorem arc (a : s.on i) (b : s.on j) (l : i≤j) :
    L i=L j ∨ (L i).Before (L j) := by
  have z := w.live.mono a b l
  rw [w.at_pos _ a,w.at_pos _ b] at z
  exact z.imp Tag.unique Tag.prior_iff.mp

theorem red (a : s.on i) (b : s.on j) (l : i<j) (z : s.slot j=0) :
    (L i).Before (L j) := by
  apply Tag.prior_iff.mp
  rw [←w.at_pos _ a,←w.at_pos _ b]
  exact w.live.posLt a b l z

theorem source (a : s.on i) (b : s.hot i) :
    (L (s.p i)).owner=(L (s.e i)).owner := by
  have v := w.live.link a b
  have x := v.fromSource
  have y := w.red x.left x.right x.lt v.boundary
  rcases Tag.owner_le y with lt|e
  · have p := v.pass.entry
    rw [w.graph _ a b,graphOf,w.at_pos _ x.left,Tag.lift_early lt] at p
    have z := (v.aperture w.live.toStem a)
    rw [w.at_pos _ x.left] at z
    exact (Pos.irrefl _ (Pos.trans z.2 (z.1.trans_eq p.2.symm))).elim
  exact e

theorem data (a : s.on i) (b : s.hot i) :
    Tag.send (L (s.e i)).owner (L i).owner (L (s.p i))=L i := by
  have v := w.live.link a b
  have p := v.pass.entry
  rw [w.graph _ a b,graphOf,w.at_pos _ v.fromSource.left,w.at_pos _ a,Tag.apply_rise] at p
  exact Tag.unique p.2

theorem ray (p : s.Ray n j i g) :
    (L j).owner.Before (L i).owner ∧
    g=graphOf (s.pos j) (Tag.rise (L j).owner (L i).owner) := by
  induction p with
  | one z b l e => subst j;exact ⟨w.jump _ z b,w.graph _ z b⟩
  | @more b a z v l u ih =>
    have t := w.live.link z v
    have edge := t.fromSource
    have ord := w.source z v
    have before := ih.1
    rw [ord] at before
    refine ⟨before.trans (w.jump _ z v),?_⟩
    have y := u.src w.live.toRoute
    have e := w.red y edge.right ((u.lt w.live.toRoute).trans edge.lt) t.boundary
    have s₀ : Pos.Supports (s.pos (s.e b)) a := by
      intro x d q
      have low := (u.func w.live.toRoute).domain q
      rw [w.at_pos _ y] at low
      refine ⟨?_,u.bound w.live.toRoute edge q⟩
      rw [w.at_pos _ edge.right]
      exact Pos.trans low (Tag.before e)
    have j' := ih.2
    rw [ord,w.at_pos _ y] at j'
    rw [j',w.at_pos _ edge.right] at s₀
    rw [w.graph _ z v,j',w.at_pos _ y,w.at_pos _ edge.right]
    exact Tag.chain before rfl (Tag.ink s₀) _

end Written
#print axioms Written.source
#print axioms Written.ray
end
end YNext.Rates
