import YNext.Lane

/-! At a page boundary the preceding root is no longer in the
current interval. Clamp a local answer to the *successor* of that
root, implemented by appending one. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


namespace Lane
variable (L : Lane)

def clamp (s : GeneratedExpr) : ℕ → GeneratedExpr
  | 0 => s
  | m+1 => match leTest s (L.limit m) with
    | .isTrue _ => raised (L.limit m)
    | .isFalse _ => s

theorem clamp_adj :
    rho (L.clamp s n)≤rho t ↔ rho s≤rho t ∧ ∀ j, j<n → rho (L.limit j)<rho t := by
  cases n with
  | zero => simp [clamp]
  | succ m =>
    have low : (∀ j, j<m+1 → rho (L.limit j)<rho t) ↔ rho (L.limit m)<rho t :=
      ⟨fun q => q _ (Nat.lt_succ_self _),
       fun h _ l => (L.grow.monotone (Nat.le_of_lt_succ l)).trans_lt h⟩
    rw [low,clamp]
    split <;> rename_i e _
    · rw [raised_eq,Order.succ_le_iff]
      exact ⟨fun q => ⟨e.trans q.le,q⟩,fun h => h.2⟩
    exact ⟨fun q => ⟨q,(lt_of_not_ge e).trans_le q⟩,fun h => h.1⟩

structure Range (L : Lane) (X : Diagram) where
  n : ℕ
  bound : Shift.R X ≤ Shift.R (L.cap n)
  early : ∀ m, m<n → Shift.R (L.cap m)<Shift.R X

def find (u : Path D X) (h : L.target X) : Range L X := by
  letI : DecidablePred (fun n => Shift.R X≤Shift.R (L.cap n)) :=
    fun n => coversTest u (L.cap_ok n)
  unfold target at h
  exact ⟨Nat.find h,Nat.find_spec h,fun _ l => lt_of_not_ge (Nat.find_min h l)⟩

namespace Range
variable {L} (p : Range L X) (u : Path D X)

def localWord : GeneratedExpr :=
  ((L.run p.n).read X u p.bound).val

def answer := L.clamp (p.localWord u) p.n

theorem local_max : rho (p.localWord u)≤rho (L.limit p.n) :=
  ((L.run p.n).read X u p.bound).property.1

theorem local_adj (h : rho t≤rho (L.limit p.n)) :
    rho (p.localWord u)≤rho t ↔ Shift.R X≤Shift.R ((L.run p.n).write t h) :=
  ((L.run p.n).read X u p.bound).property.2 _ h

theorem high : rho (p.answer u)≤rho (L.limit p.n) :=
  L.clamp_adj.mpr ⟨p.local_max u,fun _ e => L.grow e⟩

theorem prior (j : ℕ) (l : j<p.n) : rho (L.limit j)<rho (p.answer u) :=
  (L.clamp_adj (s:=p.localWord u) (n:=p.n) |>.mp le_rfl).2 _ l

theorem source : L.source (p.answer u) := ⟨_,p.high u⟩

theorem high_enough : Shift.R X≤Shift.R (L.write (p.answer u) (p.source u)) := by
  rw [L.write_at _ (show Index (p.answer u) L.limit from ⟨p.n,p.high u,p.prior u⟩)]
  exact (p.local_adj u (p.high u)).mp ((L.clamp_adj (n:=p.n) (s:=p.localWord u)).mp le_rfl).1

theorem least (b : L.source t) (k : Shift.R X≤Shift.R (L.write t b)) :
    rho (p.answer u)≤rho t := by
  have l : p.n≤(L.get t b).n :=
    le_of_not_gt (fun g => (p.early _ g).not_ge (k.trans (L.high b)))
  rcases l.eq_or_lt with r|r
  · let y : Index t L.limit := ⟨p.n,by rw [r];exact (L.get t b).bound,
      fun _ e => (L.get t b).early _ (by omega)⟩
    rw [L.write_at b y] at k
    exact L.clamp_adj.mpr ⟨(p.local_adj u y.bound).mpr k,y.early⟩
  exact (p.high u).trans ((L.get t b).early _ r).le

theorem adj (b : L.source t) :
    rho (p.answer u)≤rho t ↔ Shift.R X≤Shift.R (L.write t b) :=
  ⟨fun v => (p.high_enough u).trans (L.le _ b v),p.least u b⟩
end Range

def read (X : Diagram) (u : Path D X) (v : L.target X) :=
  (L.find u v).answer u

theorem read_ok (u : Path D X) (v : L.target X) : L.source (L.read X u v) :=
  (L.find u v).source u

theorem adj (u : Path D X) (v : L.target X) (b : L.source t) :
    rho (L.read X u v)≤rho t ↔ Shift.R X≤Shift.R (L.write t b) :=
  (L.find u v).adj u b
end Lane
#print axioms Lane.read
#print axioms Lane.adj
end YNext.Book
