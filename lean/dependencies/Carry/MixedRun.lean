/-
Adapted from OneY/PairPTO/Geometric.lean in Phyrion1343/WO-PTO-Lean
at e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
See ../LICENSE-WO-PTO-Lean. The top price stays unscaled and
the resulting descent works with r+1 bands but r scaled bands.
-/
import Carry.MixedPort
import Carry.MixedFuel

namespace OneY.PairPTO.Native.Mixed
open Numeric
variable {r n m l c u k j : Nat} {D E : Scores} {f e : Nat → Nat} {t : ZeroY.Expr}

def Ready (r n : ℕ) (D : Scores) (f : ℕ → ℕ) (t : ZeroY.Expr) (l : ℕ) :=
  Fuel r 2 n D f t l ∧ Upper r n D (scores (word t)) f

def Dock (r n : ℕ) (D : Scores) (f : ℕ → ℕ) (t : ZeroY.Expr) :=
  Port r 2 n D f t ∧ Upper r n D (scores (word t)) f

theorem pay (h : Ready r n D f t (l+1)) (hr : 0<r)
    (cu : c<u) (un : u<n) (hk : k<r+1) (p : j+1≤D k c u) :
    ∃ g v, ExpansionPath t v ∧ Ready r (n+(u-c)) (Scores.copy D c u k j) g v l := by
  obtain ⟨a,b⟩ := h
  let x := t.values.length-1
  have inside : ∀ {i}, i<n → f i<x := fun h =>
    Nat.lt_trans (Nat.lt_succ_self _) (a.inside h)
  have len : t.values.length=x+1 := by
    have := a.inside un
    unfold x
    omega
  have alive : (word t).row.forest.Ancestor (f u) x :=
    (ParentForest.Ancestor.direct (F := (word t).row.forest) (a.follower un)).trans
      (a.active un)
  obtain ⟨t',path,len',_,_,q,root⟩ := endpoint t len (.inl alive)
    (a.scale.increasing cu un) (payable a.scale b cu un hk p)
  have tr := transition (s:=r+1) a.scale.increasing inside cu un len' q root
  have scaled := a.scale.simulate cu un (lower tr)
  have pos : 0 < k ∨ 0 < price 2 r k j := by unfold price;split <;> omega
  obtain ⟨v,more,next,z⟩ := spend a pos cu un rfl len' q root (upper b cu un hk tr) scaled
  exact ⟨_,v,(path.tail 1).trans more,z,next⟩

theorem prepare (hr : 0<r) (p : Scores.Prepare (r+1) n D m E e) (l : ℕ) :
    ∃ L, ∀ {f t}, Ready r n D f t L → ∃ g v, ExpansionPath t v ∧ Ready r m E g v l := by
  induction p generalizing l with
  | refl => exact ⟨l, fun h => ⟨_,_,.refl _,h⟩⟩
  | step _ cu un hk p ih =>
    obtain ⟨L,run⟩ := ih (l+1)
    refine ⟨L,?_⟩
    intro f t h
    obtain ⟨g,v,path,a⟩ := run h
    obtain ⟨g',v',more,a'⟩ := pay a hr cu un hk p
    exact ⟨g',v',path.trans more,a'⟩

theorem run (hr : 0<r) (h : Dock r n D f t) (q : Scores.Round (r+1) n D m E) :
    ∃ g v, StrictDescent v t ∧ Dock r m E g v := by
  obtain ⟨w,F,e,p,lt,rfl⟩ := q
  obtain ⟨L,act⟩ := prepare hr p 0
  obtain ⟨a,first,b,supply⟩ := fuel h.1 h.2 L
  obtain ⟨g,d,path,last⟩ := act (f:=f) (t:=a) ⟨supply,b⟩
  obtain ⟨v,tail,c,next⟩ := trim last.1.toLive last.2 lt
  refine ⟨g,v,?_,next,c⟩
  rcases (path.trans tail).eq_or_strictDescent with rfl | descent
  · exact first
  · exact Relation.TransGen.trans descent first

theorem rank_le (hr : 0<r) {x : ℕ × Scores} {s : GeneratedExpr}
    (a : Acc (R (r+1)) x) (p : Dock r x.1 x.2 f s.val) : a.rank ≤ rho s := by
  induction a generalizing s f with
  | intro x _ ih =>
    rw [Acc.rank_eq, Ordinal.iSup_le_iff]
    rintro ⟨c,step⟩
    obtain ⟨g,w,lt,rep⟩ := run hr p step
    obtain ⟨k,path⟩ := s.property
    let v : GeneratedExpr := ⟨w,k,path.trans (path_of_strictDescent lt)⟩
    exact Order.succ_le_iff.mpr ((ih c step (s:=v) rep).trans_lt ((rho_lt_iff v s).mpr lt))

#print axioms run
#print axioms rank_le
end OneY.PairPTO.Native.Mixed
