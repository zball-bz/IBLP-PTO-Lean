import Capacity.Induction

/-! A fixed name refuting the minimum principle. It is enough that
every concrete positive fact has a strictly earlier one after a
single move with a prescribed amount of remaining space. -/
namespace GapStudy.Refutation
open OneY.PairPTO.ACA Scale ThreeSort ThreeSort.Arithmetic ThreeSort.Arithmetic.Primitive
variable {C : Scale}

structure Opponent (L : Ledger C) (q : Presented) where
  E (w) : L.R.D w
  pass {w u} (g : C.G.Hom w u) : L.R.map g (E w) = E u
  start (m : ℕ) : ∃ w, m ≤ C.pay w ∧ ∃ n, L.lower.has (w:=w) n (E w)
  domain {w n} : L.lower.has (w:=w) n (E w) → q.domain n
  back (m : ℕ) : ∃ d, ∀ ⦃w⦄, d ≤ C.pay w → ∀ n, L.lower.has (w:=w) n (E w) →
    ∃ v, Nonempty (C.G.Hom w v) ∧ m ≤ C.pay v ∧ ∃ j, L.lower.has (w:=v) j (E v) ∧ q.relation j n

namespace Opponent
variable {L : Ledger C} {q : Presented} (O : Opponent L q) {x y : C.Seq}

def real (x : C.Seq) : C.Stream L.R x := fun i => O.E (x.atN i)

theorem along (f : C.Arrow x y) : C.along L.R f (O.real x) = O.real y :=
  funext fun i => O.pass (f.app i)

theorem inside {a : ℕ → ℕ} (h : L.lower.read.app (w:=x) a (O.real x)) :
    Late fun i => standard (indexOf q.domain_code) (a i) (a i) := by
  rw [q.domain_test.exact]
  apply C.late_reg x
  intro y f
  obtain ⟨z,g,t⟩ := h f
  rw [O.along] at t
  exact ⟨z,g,0,fun i _ => O.domain (t i)⟩

theorem descend {a : ℕ → ℕ} (h : L.lower.read.app (w:=x) a (O.real x)) :
    ∃ y, ∃ f : C.Arrow x y, ∃ b : ℕ → ℕ, L.lower.read.app (w:=y) b (O.real y) ∧
      Late fun i => standard (indexOf q.relation_code) (b i) (a (f.ix i)) := by
  rw [q.relation_test.exact]
  obtain ⟨y,f,t⟩ := L.lower.reveal h
  rw [O.along] at t
  have u (m) : ∃ i, m ≤ i ∧ ∃ v, m ≤ C.pay v ∧ Nonempty (C.G.Hom (y.atN i) v) ∧
      ∃ j, L.lower.has (w:=v) j (O.E v) ∧ q.relation j (a (f.ix i)) := by
    obtain ⟨d,p⟩ := O.back m
    obtain ⟨v,g,b,e⟩ := p ((Nat.le_max_left d m).trans (y.enough _)) _ (t _)
    exact ⟨max d m,Nat.le_max_right _ _,v,b,g,e⟩
  choose i e v t g b l r using u
  let z : C.Seq := ⟨v,t⟩
  let k : C.Arrow y z := ⟨i,e,fun m => Classical.choice (g m)⟩
  exact ⟨z,thenMap f k,b,L.lower.of_seen l,0,fun i _ => r i⟩

theorem bad : ∃ x, L.view.Bad q (O.real x) := by
  choose w e a h using O.start
  let x : C.Seq := ⟨w,e⟩
  refine ⟨x,⟨a,L.lower.of_seen h⟩,?_,?_⟩
  · intro y f b t
    change L.lower.read.app b (C.along L.R f (O.real x)) at t
    rw [O.along] at t
    exact O.inside t
  intro y f b t
  change L.lower.read.app b (C.along L.R f (O.real x)) at t
  rw [O.along] at t
  obtain ⟨z,g,c,h,r⟩ := O.descend t
  refine ⟨z,g,c,?_,r⟩
  change L.lower.read.app c (C.along L.R g (C.along L.R f (O.real x)))
  rwa [O.along,O.along]

include O in
theorem reject {r : ℕ} (t : L.Batch) (a : L.view.Adequate r) :
    ¬ derives (Tagged.T r) q.declared := by
  obtain ⟨_,b⟩ := O.bad
  exact L.view.obstruction L.natural (L.induction t) a b

#print axioms reject
end Opponent
end GapStudy.Refutation
