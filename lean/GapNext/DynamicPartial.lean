import GapNext.DynamicClosure

/-! The natural return map on arbitrary finite supports, with all comparisons of
root labels retained. Points outside the support are intentionally unconstrained. -/
namespace GapStudy.GapNext.Dynamic
open OneY.PairPTO OneY.PairPTO.Window.Relax
open OneY.PairPTO.Source (Request schedule fair Stage)
open Ordinal
variable {r m n i j k c u p q a t l : ℕ}


variable {p x y : Point (r+1)}

structure Partial (A : Finset (Point (r+1))) (p x y : Point (r+1)) where
  map : Point (r+1) → Point (r+1)
  inc : ∀ {i j}, i ∈ A → j ∈ A → i < j → map i < map j
  below : ∀ {i}, i ∈ A → map i < x
  fixed : ∀ {i}, i ∈ A → i < x → map i=i
  keep : ∀ {q i j}, q ∈ A → i ∈ A → j ∈ A → Edge q i j → Edge (map q) (map i) (map j)
  endAt : ∀ {q i}, q ∈ A → i ∈ A → q < p → Edge q i y → Edge (map q) (map i) x

theorem partial_exists {A : Finset (Point (r+1))} (mem : x ∈ A) (h : ∀ i ∈ A, i < y)
    (e : Edge p x y) : Nonempty (Partial A p x y) := by
  classical
  let a := A.orderIsoOfFin rfl
  let f (i : Fin A.card) := (a i).val
  let g (i : Point (r+1)) (l : i∈A) := a.symm ⟨i,l⟩
  have eq (i) (l : i∈A) : f (g i l)=i := congrArg Subtype.val (a.apply_symm_apply _)
  have red : Edge p (f (g x mem)) y := (eq x mem).symm ▸ e
  obtain ⟨d,u,b,v,o,t⟩ := complete f (g x mem) (fun _ _ m => a.strictMono m)
    (fun i => h _ (a i).property) red
  let z (i : Point (r+1)) := if l : i ∈ A then d (g i l) else i
  have val (i) (l : i∈A) : z i=d (g i l) := dif_pos l
  rw [eq] at b t
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · intro i j s r w
    rw [val i s,val j r]
    exact u (a.symm.strictMono (show (⟨i,s⟩ : A) < ⟨j,r⟩ from w))
  · intro i s
    rw [val i s]
    exact b _
  · intro i s w
    rw [val i s,v _ (a.symm.strictMono (show (⟨i,s⟩ : A) < ⟨x,mem⟩ from w)),eq]
  · intro q i j a i' j' m
    rw [val q a,val i i',val j j']
    exact o _ _ _ (by rw [eq,eq,eq];exact m)
  intro q i a i' l m
  rw [val q a,val i i']
  exact t _ _ ((eq q a).trans_lt l) (by rw [eq,eq]; exact m)

#print axioms partial_exists
end GapStudy.GapNext.Dynamic

