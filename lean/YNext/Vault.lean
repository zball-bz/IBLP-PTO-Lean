import YNext.MoveNames

/-! A finite set of ordered price groups with two independent
reservations. The inner reservation leaves arbitrary space for the
red positions in front of a long-row boundary. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}
variable {p q w : Fee r H} {x y z a b c : Name r H}
variable {f g : Name r H → Name r H} {S T : Finset (Name r H)}

open Classical

namespace Cluster
variable {C D : Cluster r H}

def armed (C : Cluster r H) (p : Fee r H) :=
  ∀ i j, i<j → Cost p (C.pos i) (C.pos j)

theorem armed.bank (h : C.armed p) : C.bank p :=
  h _ _ (by decide : (0 : Fin 4)<3)

theorem armed.free (h : C.armed p) (i : Fin 4) : (C.pos i).free :=
  Name.above (C.first i) (Cost.left h.bank)

theorem stock_all (pay : Cost p x y) (cheap : q.Before p) (root : q.root<x)
    (prior : ∀ a∈S, a<x) (n : ℕ) :
    ∃ t : ℕ→Cluster r H, (t n).high=x ∧
      (∀ i, i≤n → (t i).armed q ∧ ∀ a∈S, a<(t i).low) ∧
      ∀ i j, i<j → j≤n → (t i).Before (t j) ∧ Cost q (t i).high (t j).high := by
  obtain ⟨f,z,h,w⟩ := funded pay cheap root prior (4*n+3)
  let t := fun i : ℕ => fun j : Fin 4 => f (4*min n i+j.val)
  have good : ∀ i, ∀ a b : Fin 4, a<b → Cost q (t i a) (t i b) :=
    fun i a b g => w _ _ (Nat.add_lt_add_left (show a.val<b.val from g) _)
      (by have:=b.isLt;omega)
  let u := fun i => Cluster.mk (t i) (fun {_ _} g => (good i _ _ g).lt)
  have top (i : ℕ) (l : i≤n) : (u i).high=f (4*i+3) :=
    congrArg f (show 4*min n i+3=4*i+3 by rw [min_eq_right l])
  have bot (i : ℕ) (l : i≤n) : (u i).low=f (4*i) :=
    congrArg f (show 4*min n i+0=4*i by rw [min_eq_right l];omega)
  refine ⟨u,(top _ le_rfl).trans z,fun i l => ⟨good i,?_⟩,?_⟩
  · rw [bot _ l];exact h _ (by omega)
  intro i j l g
  rw [Before,top _ (l.le.trans g),bot _ g,top _ g]
  exact ⟨(w _ _ (by omega) (by omega)).lt,w _ _ (by omega) (by omega)⟩

theorem prepared (n : ℕ) (l : i<j) (u : j<H) :
    let p : Fee r H := ⟨r,Name.pin r ⟨i,l.trans u⟩⟩
    ∃ t : ℕ→Cluster r H, (∀ v, v≤n → (t v).armed p) ∧
      ∀ a b, a<b → b≤n → (t a).Before (t b) ∧ Cost p (t a).high (t b).high := by
  let p : Fee r H := ⟨r,Name.pin r ⟨i,l.trans u⟩⟩
  have eq : p.Before ⟨r,Name.pin r ⟨j,u⟩⟩ :=
    .inr ⟨rfl,Name.pin_lt (show (⟨i,l.trans u⟩ : Fin H)<⟨j,u⟩ from l)⟩
  obtain ⟨t,_,b,g⟩ := stock_all (Cost.initial (Nat.lt_succ_self r) ⟨j,u⟩) eq
    (Name.focus (Name.first_free _ _) _) (S:=∅) (by simp) n
  exact ⟨t,fun _ u => (b _ u).1,g⟩

theorem interior (c : C.armed p) (l : k<p.band) (n : ℕ) :
    ∃ t : ℕ→Cluster r H,
      (∀ i, i<n → C.pos 1<(t i).low ∧ (t i).high<C.pos 2 ∧ (t i).low.free ∧
       ∀ a : Fin 4, Cost ⟨k,(t i).pos a⟩ ((t i).pos a) C.high) ∧
      (∀ i j, i<j → j<n → (t i).Before (t j)) := by
  have w := c 2 3 (by decide)
  obtain ⟨f,e,u,q⟩ := Strong.supply w (S:={C.pos 1})
    (by intro x z;rw [Finset.mem_singleton.mp z];exact C.strict (by decide : (1:Fin 4)<2)) (4*n)
  let g := fun i : ℕ => fun j : Fin 4 => f (4*i+j.val)
  have valid (i : ℕ) (h : i<n) : StrictMono (g i) := by
    intro a b l
    exact (q _ _ (Nat.add_lt_add_left (show a.val<b.val from l) _)
      (by have:=b.isLt;omega)).2.1
  let t : ℕ→Cluster r H := fun i => if h : i<n then ⟨g i,valid i h⟩ else C
  have val {i} (h : i<n) (j) : (t i).pos j=f (4*i+j.val) := by rw [show t i=_ from dif_pos h]
  have inner {i} (h : i<n) (a) : Strong p.band ((t i).pos a) (C.pos 2) := by
    rw [val h,←e]
    exact q _ _ (by have:=a.isLt;omega) le_rfl
  refine ⟨t,?_,?_⟩
  · intro i h
    refine ⟨?_,(inner h 3).2.1,(inner h 0).1,?_⟩
    · rw [low,val h];exact u _ (by omega) _ (Finset.mem_singleton_self _)
    intro a
    exact ((inner h a).trans (Strong.of_loan w)).2.2 _ l
  intro i j b z
  rw [Before,low,high,val z,val (b.trans z)]
  exact (q _ _ (by omega) (by omega)).2.1

end Cluster

#print axioms Cluster.interior
#print axioms Cluster.prepared
end YNext.Priced
