import GapNext.DynamicPartial

/-! Arbitrary finite homogeneous systems at a fixed label below the paying root. -/
namespace GapStudy.GapNext.Dynamic
open OneY.PairPTO OneY.PairPTO.Window.Relax
open OneY.PairPTO.Source (Request schedule fair Stage)
open Ordinal
variable {r m n i j k c u p q a t l : ℕ}


variable {p q x y : Point (r+1)}

structure Dense (q x : Point (r+1)) (n : ℕ) where
  row : ℕ → Point (r+1)
  above : ∀ {i}, i < n → q < row i
  below : ∀ {i}, i < n → row i < x
  inc : ∀ {i j}, i < j → j < n → row i < row j
  edge : ∀ {i j}, i < j → j < n → Edge q (row i) (row j)
  terminal : ∀ {i}, i < n → Edge q (row i) x

theorem many (h : q < p) (l : p < x) (w : Edge p x y) (n : ℕ) :
    Nonempty (Dense q x n) := by
  classical
  induction n with
  | zero =>
    exact ⟨fun _ => x,fun i => by omega,fun i => by omega,
      fun i j => by omega,fun i j => by omega,fun i => by omega⟩
  | succ n ih =>
    obtain ⟨u⟩ := ih
    let A := insert q (insert x ((Finset.range n).image u.row))
    have m : x ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have b : q ∈ A := Finset.mem_insert_self _ _
    have a {i} (z : i < n) : u.row i ∈ A :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr z)))
    have z : x < y := (rel_shape w).2.2
    have small (i) (s : i ∈ A) : i < y := by
      rcases Finset.mem_insert.mp s with rfl|d
      · exact h.trans (l.trans z)
      rcases Finset.mem_insert.mp d with rfl|d
      · exact z
      obtain ⟨j,e,rfl⟩ := Finset.mem_image.mp d
      exact (u.below (Finset.mem_range.mp e)).trans z
    obtain ⟨g⟩ := partial_exists m small w
    have fq := g.fixed b (h.trans l)
    have qg := g.inc b m (h.trans l)
    have last := g.endAt b m h (weaken h w)
    rw [fq] at qg last
    let d (i : ℕ) := if i < n then u.row i else x
    have drive {i} (k : i < n+1) : d i ∈ A := by
      unfold d
      split
      · exact a (by assumption)
      exact m
    have inside {i j} (s : i < j) (t : j < n+1) : d i < d j ∧ Edge q (d i) (d j) := by
      have f : i < n := by omega
      rw [show d i=_ from if_pos f]
      unfold d
      split
      · next l => exact ⟨u.inc s l,u.edge s l⟩
      exact ⟨u.below f,u.terminal f⟩
    have hold {i} (f : i < n) : Edge q (g.map (u.row i)) (g.map x) := by
      have r := g.keep b (a f) m (u.terminal f)
      rwa [fq] at r
    refine ⟨fun i => g.map (d i),?_,fun z => g.below (drive z),
      fun s t => g.inc (drive (s.trans t)) (drive t) (inside s t).1,?_,?_⟩
    · intro i k
      rw [←fq]
      apply g.inc b (drive k)
      unfold d
      split
      · exact u.above (by assumption)
      exact h.trans l
    · intro i j s t
      rw [←fq]
      exact g.keep b (drive (s.trans t)) (drive t) (inside s t).2
    intro i k
    unfold d
    split
    · exact chain (hold (by assumption)) last
    exact last

#print axioms many
end GapStudy.GapNext.Dynamic

