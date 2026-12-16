import YNext.CutCredit

/-! An arbitrary finite set of ordered groups, each with its own
internal reflection grant. One fixed public charge funds the entire
construction, including repeated positions in the public band. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}
variable {p q w : Fee r H} {x y z a b c : Name r H}
variable {f g : Name r H → Name r H} {S T : Finset (Name r H)}

open Classical

theorem fresh (pay : Cost p x y) (cheap : q.Before p) (root : q.root<x)
    (prior : ∀ a∈S, a<x) :
    ∃ z, Cost q z x ∧ ∀ a∈S, a<z ∧ (Cost q a x → Cost q a z) := by
  let T := insert q.root (insert x S)
  have b : Below T y := by
    intro a h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact root.le.trans pay.lt.le
    rcases Finset.mem_insert.mp h with rfl|h
    · exact pay.lt.le
    exact (prior _ h).le.trans pay.lt.le
  obtain ⟨f,g⟩ := transfer pay b
  have x0 : x∈T := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have p0 : q.root∈T := Finset.mem_insert_self ..
  have fee : q.map f=q := by rw [Fee.map,g.fixed _ root]
  refine ⟨f x,?_,?_⟩
  · have y0 := g.last q x p0 x0 cheap (pay.cheaper cheap root.le)
    rwa [g.cut,fee] at y0
  intro a h
  have a0 : a∈T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have l := prior _ h
  have t := g.strict _ a0 _ x0 l
  rw [g.fixed _ l] at t
  refine ⟨t,fun c => ?_⟩
  have w := g.internal _ _ _ p0 a0 x0 pay.lt c
  rwa [g.fixed _ l,fee] at w

theorem funded (pay : Cost p x y) (cheap : q.Before p) (root : q.root<x)
    (prior : ∀ a∈S, a<x) (n : ℕ) :
    ∃ t : ℕ→Name r H, t n=x ∧ (∀ i, i≤n → ∀ a∈S, a<t i) ∧
      ∀ i j, i<j → j≤n → Cost q (t i) (t j) := by
  induction n with
  | zero => exact ⟨fun _ => x,rfl,fun _ _ => prior,by intro i j l h;omega⟩
  | succ n ih =>
    obtain ⟨t,e,u,a⟩ := ih
    let U := S ∪ (Finset.range n).image t
    have b : ∀ z∈U, z<x := by
      intro z m
      rcases Finset.mem_union.mp m with l|l
      · exact prior _ l
      obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp l
      exact ((a _ _ (Finset.mem_range.mp h) le_rfl).lt).trans_eq e
    obtain ⟨v,w,m⟩ := fresh pay cheap root b
    have g : ∀ i, i<n → Cost q (t i) v := by
      intro i l
      have u := m _ (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_range.mpr l)))
      exact u.2 (by rw [←e];exact a _ _ l le_rfl)
    refine ⟨fun j => if j<n then t j else if j=n then v else x,by simp,?_,?_⟩
    · intro j l c q
      dsimp only
      split
      next u' => exact u _ u'.le _ q
      split
      · exact (m _ (Finset.mem_union_left _ q)).1
      exact prior _ q
    intro i j h hj
    dsimp only
    split_ifs <;> first | exact w | exact a i j h (by omega) | exact g i (by omega) |
      exact (g i (by omega)).follow w | omega

namespace Cluster

def Before (C D : Cluster r H) := C.high<D.low

theorem stock (pay : Cost p x y) (cheap : q.Before p) (root : q.root<x)
    (prior : ∀ a∈S, a<x) (n : ℕ) :
    ∃ t : ℕ→Cluster r H, (t n).high=x ∧
      (∀ i, i≤n → (t i).bank q ∧ ∀ a∈S, a<(t i).low) ∧
      ∀ i j, i<j → j≤n → (t i).Before (t j) ∧ Cost q (t i).high (t j).high := by
  obtain ⟨f,z,h,w⟩ := funded pay cheap root prior (4*n+3)
  let t := fun i : ℕ => fun j : Fin 4 => f (4*min n i+j.val)
  have strict : ∀ i, StrictMono (t i) := by
    intro i a b g
    exact (w _ _ (Nat.add_lt_add_left (show a.val<b.val from g) _)
      (by have:=b.isLt;omega)).lt
  let u := fun i => Cluster.mk (t i) (strict i)
  have top (i : ℕ) (l : i≤n) : (u i).high=f (4*i+3) :=
    congrArg f (show 4*min n i+3=4*i+3 by rw [min_eq_right l])
  have bot (i : ℕ) (l : i≤n) : (u i).low=f (4*i) :=
    congrArg f (show 4*min n i+0=4*i by rw [min_eq_right l];omega)
  refine ⟨u,(top _ le_rfl).trans z,?_,?_⟩
  · intro i l
    rw [bank,top _ l,bot _ l]
    exact ⟨w _ _ (by omega) (by omega),h _ (by omega)⟩
  intro i j l g
  rw [Before,top _ (l.le.trans g),bot _ g,top _ g]
  exact ⟨(w _ _ (by omega) (by omega)).lt,w _ _ (by omega) (by omega)⟩

theorem initial (n : ℕ) (l : i<j) (u : j<H) :
    let p : Fee r H := ⟨r,Name.pin r ⟨i,l.trans u⟩⟩
    ∃ t : ℕ→Cluster r H, (∀ v, v≤n → (t v).bank p) ∧
      ∀ a b, a<b → b≤n → (t a).Before (t b) ∧ Cost p (t a).high (t b).high := by
  let p : Fee r H := ⟨r,Name.pin r ⟨i,l.trans u⟩⟩
  have eq : p.Before ⟨r,Name.pin r ⟨j,u⟩⟩ :=
    .inr ⟨rfl,Name.pin_lt (show (⟨i,l.trans u⟩ : Fin H)<⟨j,u⟩ from l)⟩
  obtain ⟨t,_,b,g⟩ := stock (Cost.initial (Nat.lt_succ_self r) ⟨j,u⟩) eq
    (Name.focus (Name.first_free _ _) _) (S:=∅) (by simp) n
  exact ⟨t,fun _ u => (b _ u).1,g⟩

end Cluster
#print axioms Cluster.initial
end YNext.Priced
