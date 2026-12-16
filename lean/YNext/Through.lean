import YNext.SupplyFront

/-! Finiteness of the active support and direct application of
reflection to an arbitrary actual low-side diagram. -/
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


def support (s : Board) (K : ℕ→Tag r) :=
  ((Finset.range (s.raw.length+1)).filter s.on).biUnion (fun i => cells (K i))

theorem uses (K : ℕ→Tag r) (o : s.on i) : In (K i) (support s K) :=
  fun _ g => Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (s.bounded o)),o⟩,g⟩

theorem packed {u : Tag r} (a : Room u) (b : u.owner.Before D ∨ u.owner=D) :
    Cluster.Full (cells u) D := by
  intro x m
  have z : ∀ y, y<u.owner.low → y<D.low := by
    intro y q
    rcases b with p|p
    · exact q.trans p.low
    rwa [←p]
  rcases Finset.mem_union.mp m with h|h
  · rcases b with t|t
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact .inl ((u.owner.last i).trans_lt t)
    rw [t] at h;exact .inr h
  left;apply z _
  cases e : u.role with
  | none => rw [e] at h;simp at h
  | some v =>
    rw [e] at h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact v.span.trans (a.2 _ e)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (v.body.last _).trans_lt (a.2 _ e)

namespace Visible
variable (a : Visible s L)
include a

theorem heads (v : (L s.tip).owner.Before D ∨ (L s.tip).owner=D) :
    Cluster.Full (support s L) D := by
  intro x m
  obtain ⟨i,h,b⟩ := Finset.mem_biUnion.mp m
  have t := (Finset.mem_filter.mp h).2
  apply packed (a.room i t) _ _ b
  have e : (L i).owner.Before (L s.tip).owner ∨ (L i).owner=(L s.tip).owner := by
    rcases a.arc t a.live.top (a.live.max t) with j|j
    · exact .inr (congrArg _ j)
    exact Tag.owner_le j
  rcases e with e|e
  · rcases v with v|v
    · exact .inl (e.trans v)
    rw [←v];exact .inl e
  rw [e];exact v

theorem recolor (c : Chart S f) (m : Rename s L K S f) : Visible (repaint s K) K := by
  refine ⟨a.toWritten.recolor c m,?_⟩
  intro i u
  have w := a.room i u
  have h := m _ u
  constructor
  · rw [←h.owner.low]
    exact c.free _ (h.owner.mem _) w.1
  intro y e
  have t := h.role
  rw [e] at t
  cases b : (L i).role with
  | none => rw [b] at t;cases t
  | some v =>
    rw [b] at t
    cases t with
    | step r =>
      rw [Strip.high,←r.body.high,←h.owner.low]
      exact c.strict _ (r.body.mem _) _ (h.owner.mem _) (w.2 _ b)
end Visible

theorem ReadyFront.through (a : ReadyFront C D k₀ s t) (u : Visible s L) (v : Visible t K)
    (z : k₀.Gate s) (h : (L k₀.P).owner=C) (cost : Permit p C D)
    (e : (K t.tip).owner.Before D ∨ (K t.tip).owner=D) :
    ∃ f V, Shift (support t K) D C p f ∧ Rename t K V (support t K) f ∧
      Visible (repaint t V) V ∧ k₀.Supply s (repaint t V) := by
  obtain ⟨f,w⟩ := cost.shift (v.heads e)
  obtain ⟨V,m⟩ := Written.mapping (s:=t) (L:=K) (chart w) (fun _ g => uses _ g)
  exact ⟨f,V,w,m,v.recolor (chart w) m,a.supply u v.toWritten w m z h⟩

#print axioms Visible.recolor
#print axioms ReadyFront.through
end
end YNext.Rates
