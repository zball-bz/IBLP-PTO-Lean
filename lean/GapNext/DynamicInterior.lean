import GapNext.DynamicFreeze

/-! A four-column pattern forces an entire interval of unbounded rooted pairs
below its first active vertex. A fifth column supplies the earlier paying root. -/
namespace GapStudy.GapNext.Dynamic
open OneY.PairPTO OneY.PairPTO.Window.Relax
open OneY.PairPTO.Source (Request schedule fair Stage)
open Ordinal
variable {r m n i j k c u p q a t l : ℕ}


open scoped Ordinal
variable {p x y z w t : Point (r+1)}

theorem limit_left (m : Edge p x y) (l : t < x) :
    ∃ u, t < u ∧ u < x := by
  let f : Fin 2 → Point (r+1) := ![t,x]
  have j : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact l
  have h : x < y := (rel_shape m).2.2
  have v (i : Fin 2) : f i < y :=
    (j.monotone (Fin.le_last i)).trans_lt h
  obtain ⟨g,a,b,e,_⟩ := complete f 1 j v m
  have q : t=g 0 := (e 0 (by decide)).symm
  exact ⟨g 1,q.trans_lt (a (by decide : (0:Fin 2)<1)),b _⟩

theorem reflect (o : x < y) (b : y < z) (l : z < w)
    (h : Edge x y z) (v : Edge p x w) (e : t < x) :
    ∃ i j k, t < i ∧ i < j ∧ j < k ∧ k < x ∧ Edge i j k := by
  let f : Fin 4 → Point (r+1) := ![t,x,y,z]
  have j : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact e
    · exact o
    exact b
  have r (i : Fin 4) : f i < w := (j.monotone (Fin.le_last i)).trans_lt l
  obtain ⟨g,a,d,q,u,_⟩ := complete f 1 j r v
  have f0 : t=g 0 := (q 0 (by decide)).symm
  exact ⟨g 1,g 2,g 3,f0.trans_lt (a (by decide : (0:Fin 4)<1)),
    a (by decide),a (by decide),d _,u 1 2 3 h⟩

theorem omega_lower (m : Edge p x y) (l : t < x) :
    ω ≤ typein (α:=Point (r+1)) (· < ·) x := by
  let C := {u : Point (r+1) // u < x}
  have a (i : C) : ∃ j : C, i < j := by
    obtain ⟨j,u,h⟩ := limit_left m i.property
    exact ⟨⟨j,h⟩,u⟩
  choose f step using a
  let s : ℕ → C := Nat.rec ⟨t,l⟩ (fun _ => f)
  have inc : StrictMono s := strictMono_nat_of_lt_succ fun i => step (s i)
  let e : ((· < ·) : ℕ → ℕ → Prop) ↪r Subrel ((· < ·) : Point (r+1) → Point (r+1) → Prop)
      (fun v => v<x) := RelEmbedding.ofMonotone s (fun _ _ h => inc h)
  rw [←type_nat_lt,←type_subrel]
  exact e.ordinal_type_le

#print axioms reflect
#print axioms omega_lower
end GapStudy.GapNext.Dynamic

