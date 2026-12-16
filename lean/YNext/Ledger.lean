import YNext.Through

/-! Both a free root and a fixed root may back a group. Using the
latter for a full pair saves one whole band in the vertical transfer.
No comparison is imposed between the funding root and later owners. -/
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


def cheap (p q : Fee r 4) := p.Before q ∨ p=q

theorem cheap.trans {a b c : Fee r 4} (x : cheap a b) (y : cheap b c) : cheap a c := by
  rcases x with x|x <;> rcases y with y|y
  · exact .inl (x.trans y)
  · rw [←y];exact .inl x
  · rw [x];exact .inl y
  exact .inr (x.trans y)

def Backed (C : Cluster r 4) (p : Fee r 4) :=
  ∃ q, cheap p q ∧ (q.root=C.low ∨ q.root.anchor) ∧ C.bank q

structure Lease (p : Fee r 4) (C D : Cluster r 4) : Prop where
  pos : C.Before D
  edge : Cost p C.high D.high
  hold : Backed C p

theorem cheap.pay (b : cheap p q) (w : Cost q x y) (u : p.root≤x) : Cost p x y := by
  rcases b with b|e
  · exact w.cheaper b u
  rwa [e]

theorem base_loan (u : Cluster.Loan k C D) : Lease (C.bill k) C D :=
  ⟨u.pos,u.paid,⟨_,.inr rfl,.inl rfl,u.inside⟩⟩

theorem Backed.carry (g : Backed C p) (u : cheap q p) : Backed C q := by
  obtain ⟨a,b,c,d⟩ := g
  exact ⟨a,u.trans b,c,d⟩

theorem Backed.bank (g : Backed C p) (u : p.root≤C.low) : C.bank p := by
  obtain ⟨a,b,_,d⟩ := g
  exact b.pay d u

theorem Backed.free (g : Backed C p) : C.low.free := by
  obtain ⟨_,_,_,d⟩ := g
  exact Cost.left d

namespace Lease
variable (a : Lease p C D)
include a

theorem shift (full : Cluster.Full S D) : ∃ f, Shift S D C p f := by
  obtain ⟨_,h,_,w⟩ := a.hold
  exact project_free w a.pos full a.edge h

theorem spend (u : cheap q p) (l : q.root≤C.high) : Lease q C D :=
  ⟨a.pos,u.pay a.edge l,a.hold.carry u⟩

theorem merge (u : cheap q p) (b : Lease q M C) : Lease q M D :=
  ⟨b.pos.trans a.pos,b.edge.follow (u.pay a.edge (b.edge.root.trans b.pos.high.le)),b.hold⟩

theorem free : C.low.free := a.hold.free

theorem fresh : D.low.free := Name.above a.pos.low.le a.free

theorem reflect (u : Visible s L) (e : (L s.tip).owner.Before D ∨ (L s.tip).owner=D) :
    ∃ f K, Shift (support s L) D C p f ∧ Rename s L K (support s L) f ∧
      Visible (repaint s K) K := by
  obtain ⟨f,w⟩ := a.shift (u.heads e)
  obtain ⟨K,t⟩ := Written.mapping (s:=s) (L:=L) (chart w) (fun _ b => uses _ b)
  exact ⟨f,K,w,t,u.recolor (chart w) t⟩
end Lease

theorem ReadyFront.paid (a : ReadyFront C D k₀ s t) (u : Visible s L) (v : Visible t K)
    (z : k₀.Gate s) (h : (L k₀.P).owner=C) (cost : Lease p C D)
    (e : (K t.tip).owner.Before D ∨ (K t.tip).owner=D) :
    ∃ f V, Shift (support t K) D C p f ∧ Rename t K V (support t K) f ∧
      Visible (repaint t V) V ∧ k₀.Supply s (repaint t V) := by
  obtain ⟨f,V,w,q,b⟩ := cost.reflect v e
  exact ⟨f,V,w,q,b,a.supply u v.toWritten w q z h⟩

#print axioms Lease.reflect
#print axioms ReadyFront.paid
end
end YNext.Rates
