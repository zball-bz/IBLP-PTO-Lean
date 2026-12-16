import YNext.Icon

/-! The original supply, including all older relay graph equations,
is recovered by reflecting only finitely many price coordinates. -/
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


namespace Front
variable (a : Front C D k₀ s t) (u : Visible s L) (v : Written t K)
  (w : Shift S D C p f) (m : Rename t K V S f)
include a u v w m

theorem rejoin (z : k₀.Gate s) (h : (L k₀.P).owner=C) (i : ℕ) (o : s.on i)
    (l : i<k₀.P) (b : s.hot i) : k₀.Rejoin s (repaint t V) i := by
  obtain ⟨y,g⟩ := a.relay _ o l b
  obtain ⟨q,e⟩ := (Paint.form t V).ray g
  have r := v.recolor (chart w) m
  have eq := (r.ray e).2
  have f₀ := (u.live.link o b).fromSource.right
  have j := (z.hotBelow u.live.toRoute o b l).1
  have k := a.retrieve u v w m z h _ f₀ (j.trans_le z.le)
  rw [z.old _ j] at k
  have h' := (a.icon u v w m z h _ f₀ (j.trans_le z.le)).pos
  rw [z.old _ j] at h'
  rw [h',k,a.retrieve u v w m z h _ o l,←u.graph _ o b] at eq
  rw [eq] at e
  exact e

theorem lowSide (z : k₀.Gate s) (h : (L k₀.P).owner=C) :
    k₀.LowSide s (repaint t V) :=
  ⟨a.icon u v w m z h,fun _ o l e => (Paint.form _ _).leg (a.leg _ o l e),
    a.rejoin u v w m z h⟩
end Front

structure ReadyFront (C D : Cluster r 4) (k : Block) (s t : Board) : Prop
    extends Front C D k s t where
  raw : t.raw=k.Q
  endAt : t.tip=k.φ (s.q k.P)
  pending : t.hot t.tip ↔ s.hot (s.q k.P)
  dest : t.hot t.tip → t.rho t.tip=s.rho (s.q k.P)

namespace ReadyFront
theorem supply (a : ReadyFront C D k₀ s t) (u : Visible s L) (v : Written t K)
    (w : Shift S D C p f) (m : Rename t K V S f) (z : k₀.Gate s) (h : (L k₀.P).owner=C) :
    k₀.Supply s (repaint t V) := by
  have q := Paint.form t V
  exact ⟨a.lowSide u v w m z h,a.raw,a.endAt,(q.hot _).trans a.pending,
    fun b => (q.rho _).trans (a.dest ((q.hot _).mp b))⟩

theorem trial (a : ReadyFront C D k₀ s t) (u : Visible s L) (v : Written t K)
    (z : k₀.Gate s) (h : (L k₀.P).owner=C) (cost : Permit p C D)
    (used : ∀ i, t.on i → In (K i) S) (full : Cluster.Full S D) :
    ∃ f V, Shift S D C p f ∧ Rename t K V S f ∧
      Written (repaint t V) V ∧ k₀.Supply s (repaint t V) := by
  obtain ⟨f,w⟩ := cost.shift full
  obtain ⟨V,m,written,_⟩ := v.lower_owners (chart w) used
  exact ⟨f,V,w,m,written,a.supply u v w m z h⟩

end ReadyFront

#print axioms Front.rejoin
#print axioms ReadyFront.trial
end
end YNext.Rates
