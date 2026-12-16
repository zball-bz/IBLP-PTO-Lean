import GapNext.LeafComplete

/-! The high children have separate smaller indices. A copied hub obtains the
index of the child that paid. The old hub keeps its previous allowance. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


structure Colors (n : ℕ) (D : Scores) where
  count : ℕ → ℕ
  value : ℕ → ℕ → ℕ
  limit : ∀ {x y}, Star D n x y → value x y < count x
  inc : ∀ {x y z}, Star D n x y → Star D n x z → y < z → value x y < value x z

namespace Colors
variable (A : Colors n D)
def trim (m : ℕ) (l : m ≤ n) : Colors m D :=
  ⟨A.count,A.value,
    fun s => A.limit ⟨s.lt,s.last.trans_le l,s.hit⟩,
    fun p q => A.inc ⟨p.lt,p.last.trans_le l,p.hit⟩ ⟨q.lt,q.last.trans_le l,q.hit⟩⟩

def left (c u k x : ℕ) :=
  if k=1 ∧ x=c then A.value c u else A.count x

def raise (h : Pay D n c u k j) : Colors (fresh n c u) (D.copy c u k j) where
  count x := if x<u then A.left c u k x else A.count (orig c u x)
  value x y := A.value (orig c u x) (orig c u y)
  limit := by
    intro x y s
    have e := h.preimage s
    split
    · next m =>
      rw [orig_before m] at e ⊢
      unfold left
      split
      · next w =>
        obtain ⟨rfl,rfl⟩ := w
        apply A.inc e (h.higher (by decide))
        have z := h.cu
        rcases h.high_primary s with ⟨l,_⟩|⟨v,t,k,_⟩
        · rwa [orig_before l]
        unfold old at k;split at k <;> omega
      exact A.limit e
    exact A.limit e
  inc p q l := A.inc (h.preimage p) (h.preimage q) (h.star_order p q l)

theorem left_le (h : Pay D n c u k j) (x : ℕ) : A.left c u k x ≤ A.count x := by
  unfold left
  split
  · next e =>
    obtain ⟨rfl,rfl⟩ := e
    exact (A.limit (h.higher (by decide))).le
  exact le_rfl

theorem count_left (h : Pay D n c u k j) (l : x < u) :
    (A.raise h).count x = A.left c u k x := if_pos l

theorem count_old (h : Pay D n c u k j) (x : ℕ) :
    (A.raise h).count (old c u x) = A.count x := by
  simp only [raise,orig_old h.cu]
  have := h.cu
  unfold old left
  split_ifs <;> first | rfl | omega

#print axioms raise
end Colors
end GapStudy.GapNext.Leaf

