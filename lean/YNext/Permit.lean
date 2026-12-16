import YNext.Activations

/-! The grant attached to a genuine vertical activation. Counter
values left of the source group need no extra reserve. An endpoint
of that group instead uses the next layer of its internal reserve. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}
variable {p q w : Fee r H} {x y z : Name r H}
variable {f g : Name r H → Name r H} {S T : Finset (Name r H)}
variable {C D E U V M N : Cluster r H}
open Classical


structure Permit (p : Fee r H) (C D : Cluster r H) : Prop where
  pos : C.Before D
  edge : Cost p C.high D.high
  base : C.reserve p.band
  extra : C.low<p.root → C.reserve (p.band+1)

theorem Fee.Before.band (h : p.Before q) : p.band≤q.band :=
  h.elim (fun a => a.le) (fun a => a.1.le)

namespace Permit
variable (a : Permit p C D)
include a

theorem cheaper (t : q.Before p) (u : q.root≤C.high) : Permit q C D := by
  refine ⟨a.pos,a.edge.cheaper t u,a.base.lower t.band,?_⟩
  intro l
  rcases t with lt|⟨e,v⟩
  · exact a.base.lower lt
  rw [e];exact a.extra (l.trans v)

theorem carry (b : Permit q M C) (t : q.Before p) : Permit q M D :=
  ⟨b.pos.trans a.pos,b.edge.follow (a.edge.cheaper t (b.edge.root.trans b.pos.high.le)),
    b.base,b.extra⟩

theorem shift (full : Cluster.Full S D) : ∃ f, Shift S D C p f := by
  rcases lt_or_ge C.low p.root with l|l
  · exact project_free (a.extra l) a.pos full a.edge (.inl (.inl (Nat.lt_succ_self _)))
  apply project_free a.base a.pos full a.edge
  rcases l.eq_or_lt with h|h
  · right;cases p;unfold Cluster.bill;congr
  exact .inl (.inr ⟨rfl,h⟩)

theorem private_root : p.root<D.low := a.edge.root.trans_lt a.pos

end Permit

namespace Cluster
theorem Loan.grant (a : Loan k E D) : Permit (E.bill k) E D :=
  ⟨a.pos,a.paid,a.inside,fun b => (lt_irrefl _ b).elim⟩

/-- The cost of a prior pair is strictly cheaper, including all
payments in the same band which end in an earlier group. -/
theorem Loan.in_front (a : Loan k E D) (i : ℕ) (M : Cluster r H) (j : Fin 4)
    (l : i<k ∨ i=k ∧ M.Before E) (u : M=E ∨ M.Before E) :
    Permit ⟨i,M.pos j⟩ E D := by
  apply a.grant.cheaper
  · exact l.imp_right (fun t => ⟨t.1,(M.last _).trans_lt t.2⟩)
  rcases u with rfl|a
  · exact M.last _
  exact (M.last _).trans a.high.le
end Cluster

/-- The four marked positions are part of a finite support and move
together under the indicated function. -/
structure Moved (S : Finset (Name r H)) (f : Name r H→Name r H)
    (M N : Cluster r H) : Prop where
  mem : ∀ i, M.pos i∈S
  eq : ∀ i, f (M.pos i)=N.pos i

namespace Moved
variable (u : Moved S f M N)
include u
theorem low : f M.low=N.low := u.eq _
theorem high : f M.high=N.high := u.eq _
theorem bill (k : ℕ) : (M.bill k).map f=N.bill k := by
  rw [Cluster.bill,Fee.map,u.low];rfl
theorem unique (e : Moved S f M E) : N=E := by
  have w : N.pos=E.pos := funext (fun i => (u.eq _).symm.trans (e.eq i))
  cases N;cases E;congr
end Moved

#print axioms Permit.shift
#print axioms Cluster.Loan.in_front
end YNext.Priced
