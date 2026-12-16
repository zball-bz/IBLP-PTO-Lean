import GapNext.TwinRoom

/-! An account of low prices and a finite list of endpoints in the strict-root order are enough to pay for every preparation. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

variable {G : Book}
namespace Account
variable {θ : O} (B : Account G (u+1) D θ) (H : Billing G D u c k j)
noncomputable section
include H

theorem cases (l : x<u+(u-c)+1) : x<u ∨ ∃z, x=old c u z ∧ z<u+1 := by
  by_cases e : x<u
  · exact .inl e
  have := H.lt
  refine .inr ⟨x-(u-c),?_,by omega⟩
  rw [old_of_ge (by omega)]
  omega

def update (H : Billing G D u c k j) : Account G (u+(u-c)+1) (D.copy c u k j) θ where
  fit := H.done B.fit
  tag := B.nextTag c k
  up := by
    intro x a b l p r
    rcases cases H l with v|⟨z,rfl,t⟩
    · rw [Scores.copy,Score.copy_internal v] at r
      rw [nextTag,nextTag,if_pos v,if_pos v]
      exact B.up (v.trans H.un) p r
    rw [Scores.copy,Score.copy_old H.lt le_rfl] at r
    rw [B.tag_old H,B.tag_old H]
    exact B.old_up H t p r
  cap := by
    intro x l
    rcases cases H l with v|⟨z,rfl,t⟩
    · rw [Scores.copy,Score.copy_internal v,nextTag,if_pos v]
      exact B.cap (v.trans H.un)
    rw [B.tag_old H,Scores.copy,Score.copy_old H.lt le_rfl]
    exact (B.old_top H t).trans_lt (B.cap t)
  carry l e v := (B.coherent H l e v).1
  same l e v := (B.coherent H l e v).2
  room := B.open_room H

#print axioms update
end
end Account
noncomputable section
variable {γ : Point (s+1)}
structure Plan (G : Book) (n : ℕ) (D : Scores) (β τ : Point (s+1)) where
  b : Account G n D (depth β)
  role : ℕ → Point (s+1)
  above : ∀ {x}, x < n → β < role x
  below : ∀ {x}, x < n → role x < τ
  inc : ∀ {x y}, x < y → y < n → role x < role y
  low : ∀ {x y i}, x < y → y < n → 0 < i → i ≤ D 0 x y →
    Edge (price β (b.tag x i)) (role x) (role y)
  high : ∀ {x y}, Star D n x y → Edge β (role x) (role y)

namespace Plan
variable (A : Plan G n D β τ)
def drop (l : m < n) : Plan G m D β (A.role m) where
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
variable (A : Plan G (u+1) D β τ)

theorem pay (h : Billing G D u c k j) :
    Edge (A.charge c k j) (A.role c) (A.role u) := by
  unfold charge
  split
  · next e =>
    subst k
    exact A.low h.lt h.un (Nat.succ_pos _) h.fee
  exact A.high (h.higher (Nat.pos_of_ne_zero (by assumption)))

theorem reflect (h : Billing G D u c k j) : Nonempty (A.Return c u k j) := by
  apply Dynamic.partial_exists (A.in_scope h.lt) _ (A.pay h)
  intro i e
  rcases Finset.mem_union.mp e with w|w
  · exact (A.in_fees_le w).trans_lt (A.above h.un)
  obtain ⟨x,l,rfl⟩ := Finset.mem_image.mp w
  exact A.inc (Finset.mem_range.mp l) h.un

#print axioms reflect
end Plan
end

end Twin
end GapStudy.GapNext.Leaf
