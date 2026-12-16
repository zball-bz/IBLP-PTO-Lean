import YNext.Page

/-! Join increasing closed intervals by taking the first admissible
page. This is needed twice, for the powers and for the alphabets. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


structure Lane where
  run : ℕ→Page
  grow : StrictMono (fun n => rho (run n).top)
  cut : ∀ n s (b : rho s≤rho (run (n+1)).top), rho (run n).top<rho s →
    Shift.R (run n).endAt<Shift.R ((run (n+1)).write s b)

namespace Lane
variable (L : Lane)

def limit (n : ℕ) := (L.run n).top
def cap (n : ℕ) := (L.run n).endAt
def source (s : GeneratedExpr) := ∃ n, rho s≤rho (L.limit n)
def target (X : Diagram) := ∃ n, Shift.R X≤Shift.R (L.cap n)

theorem rising : StrictMono (fun n => Shift.R (L.cap n)) :=
  strictMono_nat_of_lt_succ (fun n => L.cut n _ le_rfl (L.grow (Nat.lt_succ_self _)))

theorem cap_ok (n : ℕ) : Path D (L.cap n) := (L.run n).end_ok

theorem within (n : ℕ) : L.source (L.limit n) := ⟨n,le_rfl⟩

def get (s : GeneratedExpr) (h : L.source s) : Index s L.limit :=
  Index.first _ _ h

def write (s : GeneratedExpr) (h : L.source s) :=
  (L.run (L.get s h).n).write s (L.get s h).bound

theorem write_at (h : L.source s) (x : Index s L.limit) :
    L.write s h=(L.run x.n).write s x.bound := by
  unfold write
  have z := (L.get s h).unique x
  congr

theorem valid (s : GeneratedExpr) (h : L.source s) : Path D (L.write s h) :=
  (L.run _).valid _ _

theorem at_cap (n : ℕ) (h : L.source (L.limit n)) :
    L.write (L.limit n) h=L.cap n :=
  L.write_at h ⟨n,le_rfl,fun _ e => L.grow e⟩

theorem prior (a : L.source s) (h : m<(L.get s a).n) :
    Shift.R (L.cap m)<Shift.R (L.write s a) := by
  obtain ⟨q,e⟩ : ∃ k, (L.get s a).n=k+1 := ⟨(L.get s a).n-1,by omega⟩
  have u : rho s≤rho (L.limit (q+1)) := by rw [←e];exact (L.get s a).bound
  let x : Index s L.limit := ⟨q+1,u,fun _ l => (L.get s a).early _ (by omega)⟩
  rw [L.write_at a x]
  exact (L.rising.monotone (show m≤q by omega)).trans_lt
    (L.cut q _ u ((L.get s a).early _ (by omega : q<(L.get s a).n)))

theorem high (h : L.source s) :
    Shift.R (L.write s h)≤Shift.R (L.cap (L.get s h).n) := (L.run _).high _ _

theorem strict (a : L.source s) (b : L.source t) (v : rho s<rho t) :
    Shift.R (L.write s a)<Shift.R (L.write t b) := by
  rcases ((L.get s a).mono (L.get t b) v.le).eq_or_lt with e|e
  · let x : Index s L.limit :=
      ⟨(L.get t b).n,v.le.trans (L.get t b).bound,fun _ l => (L.get s a).early _ (by omega)⟩
    rw [L.write_at a x]
    exact (L.run _).strict _ _ v
  exact (L.high a).trans_lt (L.prior b e)

theorem le (a : L.source s) (b : L.source t) (v : rho s≤rho t) :
    Shift.R (L.write s a)≤Shift.R (L.write t b) := by
  rcases v.eq_or_lt with e|e
  · have := rho_inj e;subst t;exact le_rfl
  exact (L.strict a b e).le

end Lane
#print axioms Lane.strict
end YNext.Book
