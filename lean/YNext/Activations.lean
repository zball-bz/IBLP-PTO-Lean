import YNext.Vault

/-! Reserve only one higher band for repeated horizontal cuts.
After a pair has moved below its old role, the lower, self-rooted
charge is sufficient to expose its sealed ladder. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}
variable {p q w : Fee r H} {x y z : Name r H}
variable {f g : Name r H → Name r H} {S T : Finset (Name r H)}
variable {C D E U V M N : Cluster r H}
open Classical


namespace Cluster

def bill (M : Cluster r H) (k : ℕ) : Fee r H := ⟨k,M.low⟩
def reserve (M : Cluster r H) (k : ℕ) := M.bank (M.bill k)

theorem reserve.left (u : M.reserve k) : M.low.free := Cost.left u

theorem reserve.lower (u : M.reserve k) (b : i≤k) : M.reserve i := by
  rcases b.eq_or_lt with rfl|e
  · exact u
  exact Cost.cheaper u (.inl e) le_rfl

theorem below_bill (h : C.Before D) (k : ℕ) : (C.bill k).Before (D.bill k) :=
  .inr ⟨rfl,C.span.trans h⟩

theorem reserve.smaller (u : M.reserve k) (b : C.Before M) (t : i≤k) : M.bank (C.bill i) :=
  Cost.cheaper (u.lower t) (below_bill b i) (C.span.trans b).le

theorem Before.low (h : C.Before D) : C.low<D.low := C.span.trans h

theorem Before.high (h : C.Before D) : C.high<D.high := lt_trans h D.span

/-- A mobile pair has its own reserved loan for a vertical turn. -/
structure Loan (k : ℕ) (M D : Cluster r H) : Prop where
  pos : M.Before D
  inside : M.reserve k
  paid : Cost (M.bill k) M.high D.high

/-- A full role may be lowered, while a mobile one may be exposed.
Neither action requires the new role to keep the old premium. -/
def Allow (k : ℕ) (M D : Cluster r H) :=
  (M=D ∧ D.reserve (k+1)) ∨ Loan k M D

namespace Loan
variable (a : Loan k M D)
include a

theorem cheap {q : Fee r H} (b : q.Before (M.bill k)) (t : q.root≤M.high) :
    Cost q M.high D.high := a.paid.cheaper b t

theorem spend {N : Cluster r H} (v : N.Before M) (w : i≤k) :
    Cost (N.bill i) M.high D.high := by
  apply a.cheap _ ((v.low.trans M.span).le)
  rcases w.eq_or_lt with rfl|e
  · exact below_bill v _
  exact .inl e

theorem carry (b : Loan i N M) (t : i≤k) : Loan i N D :=
  ⟨b.pos.trans a.pos,b.inside,b.paid.follow (a.spend b.pos t)⟩

theorem expose (full : Full S D) (input : D.reserve k) :
    ∃ f, Shift S D M (M.bill k) f :=
  project (input.smaller a.pos le_rfl) a.inside a.pos full a.paid (.inr rfl)

end Loan

theorem allow_lower (b : Allow k M D) (e : i≤k) : Allow i M D := by
  rcases b with ⟨rfl,v⟩|g
  · exact .inl ⟨rfl,v.lower (Nat.succ_le_succ e)⟩
  refine .inr ⟨g.pos,g.inside.lower e,?_⟩
  rcases e.eq_or_lt with rfl|e
  · exact g.paid
  exact g.paid.cheaper (.inl e) M.span.le

theorem new_loan (c : D.reserve (k+1)) (older : ∀ x∈S, x<D.low) :
    ∃ M, Loan k M D ∧ ∀ x∈S, x<M.low := by
  obtain ⟨t,endAt,tail,pairs⟩ := Strong.supply c older 4
  let M : Cluster r H := ⟨fun j => t j.val,by
    intro i j l
    exact (pairs _ _ (show i.val<j.val from l) (Nat.le_of_lt j.isLt)).2.1⟩
  have a : Strong (k+1) M.high D.low := by
    rw [←endAt];exact pairs 3 4 (by decide) le_rfl
  have b : Strong (k+1) M.low M.high := pairs 0 3 (by decide) (by decide)
  exact ⟨M,⟨a.2.1,b.to_cheap (Nat.lt_succ_self _) le_rfl,
    (a.trans (Strong.of_loan c)).to_cheap (Nat.lt_succ_self _) M.span.le⟩,tail 0 (by decide)⟩

end Cluster
#print axioms Cluster.new_loan
#print axioms Cluster.Loan.expose
end YNext.Priced
