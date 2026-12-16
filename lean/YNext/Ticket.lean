import YNext.Balances
import YNext.PaidWork

/-! The upper ticket in the 030 predicates, including its graph
bound, also moves by the same finite order map. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}
open IBLP IBLP.WF030.Board IBLP.WF030.Block
variable {s t : Board} {k₀ : Block} {g h : Graph}

variable {L K V : ℕ→Tag r}

variable {a b : Tag r}

def limit (a : Tag r) (j : ℕ) : Rank := (a.pt,j)

theorem Same.bound {a b t v : Tag r} (w : Chart S f) (e : Same S f a b)
    (u : Same S f t v) (h : prior (limit a i) (limit t j)) :
    prior (limit b i) (limit v j) := by
  rcases h with h|⟨h,l⟩
  · exact .inl (Tag.before (Same.order w e u (Tag.prior_iff.mp h)))
  exact .inr ⟨congrArg Tag.pt (e.eq u (Tag.unique h)),l⟩

namespace Visible
variable (u : Visible s L) (c : Chart S f) (m : Rename s L K S f)
include u c m

theorem insideTag (z : Same S f a b) (h : InsideB (limit a j) s) (o : s.on i) :
    prior ((repaint s K).rank i) (limit b j) := by
  have w := Paint.form s K
  have t := h.lt i
  change prior (s.pos i,s.slot i) _ at t
  change prior ((repaint s K).pos i,(repaint s K).slot i) _
  rw [u.at_pos _ o] at t
  rw [Paint.write o,w.slot]
  exact Same.bound c (m i o) z t

theorem insideGraph (z : Same S f a b) (h : InsideB (limit a j) s)
    (o : s.on i) (v : s.hot i) : Pos.Has b.pt ((repaint s K).J i) := by
  have t := h.graph v
  have l := (u.live.link o v).fromSource
  have bnd := Tag.paid_band (u.red l.left l.right l.lt (u.live.link o v).boundary)
    (u.source o v)
  rw [u.graph _ o v,u.at_pos _ l.right] at t
  have p := (Tag.has_iff (v:=a) bnd (u.real _ l.right) (u.jump _ o v) rfl).mp t
  have w := (m _ l.right).alter (m _ o).owner
  rw [Paint.outgoing _ o v]
  exact Tag.has_of (before_group c (m _ l.right).owner (m _ o).owner (u.jump _ o v))
    rfl (p.imp (w.eq z) (Same.order c w z))

theorem budget (z : Same S f a b) (h : InsideB (limit a j) s) :
    InsideB (limit b j) (repaint s K) := by
  have w := u.recolor c m
  let t := repaint s K
  have r : ∀ i, t.on i → prior (t.rank i) (limit b j) :=
    fun _ o => u.insideTag c m z h o
  have q : ∀ i, t.on i → t.hot i → Pos.Has b.pt (t.J i) :=
    fun _ o n => u.insideGraph c m z h o (((Paint.form s K).hot _).mp n)
  exact w.live.toRoute.bound (r _ w.live.top) (q _ w.live.top)
end Visible

def grant (C D : Cluster r 4) : PaidMap := ⟨Tag.rise C D⟩

theorem ferry (l : C.Before D) (h : a.owner=C) (g : b.owner=C) (u : a.band=0) :
    PaidFerry (grant C D) a.pt b.pt ((grant C D).back b.pt) := by
  refine ⟨rfl,?_,fun m => Tag.mono l (.inr g) m⟩
  intro x e
  obtain ⟨w,t,rfl⟩ := Tag.lt_iff.mp e
  have k : w.owner.Before a.owner := by
    rcases Tag.owner_le t with p|p
    · exact p
    exact ((Tag.paid_band t p).ne u.symm).elim
  rw [h] at k
  exact Tag.lift_early k

#print axioms Visible.budget
#print axioms ferry
end
end YNext.Rates
