import YNext.Permit

/-! A vertical activation is available after every later contraction.
Only a strictly cheaper fee survives at the moved endpoint. All
internal loans are preserved independently of that fee. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}
variable {p q w : Fee r H} {x y z : Name r H}
variable {f g : Name r H → Name r H} {S T : Finset (Name r H)}
variable {C D E U V M N : Cluster r H}
open Classical


namespace Shift
variable (a : Shift S D E p f)
include a

theorem move (b : ∀ i, M.pos i∈S) : ∃ N, Moved S f M N := by
  let N : Cluster r H := ⟨f ∘ M.pos,fun {_ _} l => a.strict _ (b _) _ (b _) (M.strict l)⟩
  exact ⟨N,b,fun _ => rfl⟩

theorem terminal_move (b : ∀ i, D.pos i∈S) : Moved S f D E := ⟨b,a.marks⟩

theorem ordering (u : Moved S f M N) (v : Moved S f C U) (l : M.Before C) :
    N.Before U := by
  rw [Cluster.Before,←u.high,←v.low]
  exact a.strict _ (u.mem _) _ (v.mem _) l

theorem earlier (u : Moved S f M N) (l : M.Before D) : N.Before E := by
  rw [Cluster.Before,←u.high];exact a.low _ (u.mem _) l

theorem fixed (u : Moved S f M N) (l : M.Before E) : N=M := by
  apply u.unique
  exact ⟨u.mem,fun i => a.fix _ ((M.last _).trans_lt l)⟩

theorem active (u : Moved S f M N) (v : M.low.free) : N.low.free := by
  rw [←u.low];exact a.free _ (u.mem _) v

theorem lock (u : Moved S f M N) (l : M.Before D) (v : M.reserve k) : N.reserve k := by
  have h := a.internal (M.bill k) M.low M.high (u.mem 0) (u.mem 0) (u.mem 3) l v
  rw [u.bill,u.low,u.high] at h
  exact h

theorem need (u : Moved S f M N) (l : M.Before D) (q0 : q.root∈S)
    (v : Permit q M C) (g : N.Before U) (e : Cost (q.map f) N.high U.high) :
    Permit (q.map f) N U := by
  refine ⟨g,e,a.lock u l v.base,fun h => ?_⟩
  apply a.lock u l (v.extra _)
  by_contra! r
  change N.low<f q.root at h
  rw [←u.low] at h
  rcases r.eq_or_lt with k|k
  · rw [k] at h;exact lt_irrefl _ h
  exact (a.strict _ q0 _ (u.mem 0) k).not_ge h.le

theorem older (u : Moved S f M N) (c : Moved S f C U) (l : C.Before D)
    (q0 : q.root∈S) (v : Permit q M C) : Permit (q.map f) N U := by
  have e := a.internal q M.high C.high q0 (u.mem _) (c.mem _) l v.edge
  rw [u.high,c.high] at e
  exact a.need u (v.pos.trans l) q0 v (a.ordering u c v.pos) e

theorem last (u : Moved S f M N) (q0 : q.root∈S) (l : q.Before p)
    (v : Permit q M D) : Permit (q.map f) N E := by
  have e := a.terminal q M.high q0 (u.mem _) v.pos l v.edge
  rw [u.high] at e
  exact a.need u v.pos q0 v (a.earlier u v.pos) e

theorem mobile (u : Moved S f M N) (l : (M.bill i).Before p)
    (v : Cluster.Loan i M D) : Cluster.Loan i N E := by
  have e := a.last u (u.mem 0) l v.grant
  rw [u.bill] at e
  exact ⟨e.pos,e.base,e.edge⟩

theorem carry (u : Moved S f M N) (v : Cluster.Allow i M D)
    (t : Permit p E D) (l : i<p.band ∨ i=p.band ∧ M.high<p.root) :
    Cluster.Allow i N E := by
  rcases v with ⟨rfl,g⟩|v
  · have e := u.unique (a.terminal_move u.mem)
    left
    refine ⟨e,t.base.lower ?_⟩
    rcases l with b|b
    · exact b
    exact (t.edge.root.not_gt (t.pos.high.trans b.2)).elim
  exact .inr (a.mobile u (l.imp_right (fun b => ⟨b.1,M.span.trans b.2⟩)) v)

end Shift

#print axioms Shift.last
#print axioms Shift.carry
end YNext.Priced
