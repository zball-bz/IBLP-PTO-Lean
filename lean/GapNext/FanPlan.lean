import GapNext.FanUpdate

/-! A finite supported realization of a separated table in the genuine strict-root order. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Fan
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}
noncomputable section
variable {γ : Point (s+1)}
structure Plan (n : ℕ) (D : Scores) (β τ : Point (s+1)) where
  b : Account n D (depth β)
  role : ℕ → Point (s+1)
  above : ∀ {x}, x < n → β < role x
  below : ∀ {x}, x < n → role x < τ
  inc : ∀ {x y}, x < y → y < n → role x < role y
  low : ∀ {x y i}, x < y → y < n → 0 < i → i ≤ D 0 x y →
    Edge (price β (b.tag x i)) (role x) (role y)
  high : ∀ {x y}, Star D n x y → Edge β (role x) (role y)

namespace Plan
variable (A : Plan n D β τ)
def drop (l : m < n) : Plan m D β (A.role m) where
  b := A.b.trim l.le
  role := A.role
  above t := A.above (t.trans l)
  below t := A.inc t l
  inc p t := A.inc p (t.trans l)
  low p t := A.low p (t.trans l)
  high e := A.high ⟨e.lt,e.last.trans l,e.hit⟩

def charge (c k j : ℕ) := if k=0 then price β (A.b.tag c (j+1)) else β

def fees : Finset (Point (s+1)) :=
  insert β ((Finset.range n).biUnion fun x => (Finset.range (D 0 x x+1)).image
    fun i => price β (A.b.tag x i))

theorem in_fees (l : x < n) (h : i ≤ D 0 x x) : price β (A.b.tag x i) ∈ A.fees :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,Finset.mem_range.mpr l,
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h))⟩)

theorem in_fees_le (e : γ ∈ A.fees) : γ ≤ β := by
  rcases Finset.mem_insert.mp e with w|w
  · exact w.le
  obtain ⟨x,l,q⟩ := Finset.mem_biUnion.mp w
  obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp q
  exact (cheap (A.b.tag_cap (Finset.mem_range.mp l)
    (Nat.le_of_lt_succ (Finset.mem_range.mp m)))).le

def scope (u : ℕ) := A.fees ∪ ((Finset.range u).image A.role)

theorem in_scope (l : x < u) : A.role x ∈ A.scope u :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr l))

abbrev Return (c u k j : ℕ) := Dynamic.Partial (A.scope u) (A.charge c k j) (A.role c) (A.role u)

end Plan
namespace Plan
variable (A : Plan (u+1) D β τ)

theorem pay (h : Charge D u c k j) :
    Edge (A.charge c k j) (A.role c) (A.role u) := by
  unfold charge
  split
  · next e =>
    subst k
    exact A.low h.lt h.un (Nat.succ_pos _) h.fee
  exact A.high (h.higher (Nat.pos_of_ne_zero (by assumption)))

theorem reflect (h : Charge D u c k j) : Nonempty (A.Return c u k j) := by
  apply Dynamic.partial_exists (A.in_scope h.lt) _ (A.pay h)
  intro i e
  rcases Finset.mem_union.mp e with w|w
  · exact (A.in_fees_le w).trans_lt (A.above h.un)
  obtain ⟨x,l,rfl⟩ := Finset.mem_image.mp w
  exact A.inc (Finset.mem_range.mp l) h.un

#print axioms reflect
end Plan
end
end Fan
end GapStudy.GapNext.Leaf

