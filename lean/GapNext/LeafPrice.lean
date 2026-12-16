import GapNext.LeafUpdate
import GapNext.DynamicMany

/-! The low charges are ranks below β. The high charge at β is strictly above
all of them, including all subsequent shifts in the bank. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s : ℕ} {β γ τ : Point (s+1)}
noncomputable section

def price (β : Point (s+1)) (a : O) : Point (s+1) :=
  if h : a < depth β then Ordinal.enum (· < ·) ⟨a,h.trans (typein_lt_type _ _)⟩ else β

theorem read {a : O} (l : a < depth β) : depth (price β a) = a := by
  rw [price,dif_pos l]
  exact typein_enum _ _

theorem cheap {a : O} (l : a < depth β) : price β a < β :=
  (typein_lt_typein (α:=Point (s+1)) (· < ·)).mp ((read l).trans_lt l)

theorem cheaper {a b : O} (h : a < b) (l : b < depth β) : price β a < price β b :=
  (typein_lt_typein (α:=Point (s+1)) (· < ·)).mp (by
    change depth (price β a) < depth (price β b)
    rw [read (h.trans l),read l]
    exact h)

theorem lower {a b : O} (h : a ≤ b) (l : b < depth β)
    (e : Edge (price β b) γ τ) : Edge (price β a) γ τ := by
  rcases h.lt_or_eq with t|rfl
  · exact Dynamic.weaken (cheaper t l) e
  exact e

structure Mark (n : ℕ) (D : Scores) (β τ : Point (s+1)) where
  d : Diagram n D
  b : Bank n D (depth β)
  role : ℕ → Point (s+1)
  above : ∀ {x}, x < n → β < role x
  below : ∀ {x}, x < n → role x < τ
  inc : ∀ {x y}, x < y → y < n → role x < role y
  low : ∀ {x y i}, x < y → y < n → 0 < i → i ≤ D 0 x y →
    Edge (price β (b.tag x i)) (role x) (role y)
  high : ∀ {x y}, Star D n x y → Edge β (role x) (role y)

namespace Mark
variable (A : Mark n D β τ)
def drop (l : m < n) : Mark m D β (A.role m) where
  d := A.d.trim l.le
  b := A.b.trim l.le
  role := A.role
  above t := A.above (t.trans l)
  below t := A.inc t l
  inc p t := A.inc p (t.trans l)
  low p t := A.low p (t.trans l)
  high e := A.high ⟨e.lt,e.last.trans l,e.hit⟩

def charge (c k j : ℕ) := if k=0 then price β (A.b.tag c (j+1)) else β

theorem pay (h : Pay D n c u k j) :
    Edge (A.charge c k j) (A.role c) (A.role u) := by
  unfold charge
  split
  · next e =>
    subst k
    exact A.low h.cu h.un (Nat.succ_pos _) h.fee
  exact A.high (h.higher (Nat.pos_of_ne_zero (by assumption)))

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

theorem reflect (h : Pay D n c u k j) : Nonempty (A.Return c u k j) := by
  apply Dynamic.partial_exists (A.in_scope h.cu) _ (A.pay h)
  intro i e
  rcases Finset.mem_union.mp e with w|w
  · exact (A.in_fees_le w).trans_lt (A.above h.un)
  obtain ⟨x,l,rfl⟩ := Finset.mem_image.mp w
  exact A.inc (Finset.mem_range.mp l) h.un

#print axioms reflect
end Mark
end
end GapStudy.GapNext.Leaf

