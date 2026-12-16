import ZThree.WindowTest

/-!
A bounded search can be made stable between two windows. Starting
with a putative uncovered stage H, arrange a pair of extra points
above H. If no consecutive cutoff can be stable on any two windows,
then at each point the corresponding window covers every previous
stage. At the last point this covers H itself. The induction is on
an actual height and the formula is the low window test.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {μ : Obj D}
    {A G H T S U V : Space D} {i j : M.R}

theorem level_eq (p : Height.Eqv S.h T.h) : level S=level T := by
  refine extensional fun x => ?_
  rw [mem_level,mem_level]
  exact ⟨fun h => h.up p.1,fun h => h.up p.2⟩

structure CutOff (μ : Obj D) (T U V : Space D) : Prop where
  low : Limit U
  high : Limit V
  lt : T < U
  rise : U < V
  base : Inside U μ
  lower : ∀ W : Space D, W < T → Covers (.atLimit U low) μ (level W)
  miss : ¬ Covers (.atLimit V high) μ (level T)

theorem Done.lower (a : A.h.has i) (g : Limit G) (p : Done A G μ i)
    (l : T < A.atPoint i) :
    Covers (.atLimit (A.window G i) (window_limit g a)) μ (level T) := by
  have u : T < A := Height.Lt.trans l (at_lt a)
  obtain ⟨j,b,q⟩ := Height.lt_iff_cut.mp u
  have f := (at_lt_at b a).mp (Height.Le.lt_trans q.2 l)
  rw [level_eq (T:=A.atPoint j) q]
  exact (finds_level _).mp (p j b f)

theorem no_stable (p : Inside G μ) (g : Limit G) (e : A ≤ G)
    (n : ¬∃ T U V, CutOff μ T U V) : ∀ i, A.h.has i → Done A G μ i := by
  have d := done_def A G μ
  have step : ∀ i, A.h.has i → A.h.has i → Done A G μ i := by
    refine A.h.wf.simple D.B.low d ?_
    intro i h ih _ j a l
    by_contra b
    have m := window_large G a
    have u := window_limit g a
    have v := window_limit g h
    apply n
    refine ⟨A.atPoint j,A.window G j,A.window G i,
      u,v,Height.Lt.le_trans (at_lt a) (Space.le_trans e m),window_mono G a h l,
      p.up m,?_,fun w => b ((finds_level v).mpr w)⟩
    exact fun _ f => Done.lower a g (ih j a l a) f
  exact fun _ a => step _ a a

omit [OrderedBasis D] in
theorem double_tip (S : Space D) :
    ∃ i j, S.next.next.h.has i ∧ S.next.next.h.has j ∧ S.next.next.h.lt i j ∧
      Height.Eqv S.h (S.next.next.h.cut i) := by
  let B := D.B
  let i := Height.tip B
  have l := S.h.has_tip
  exact ⟨Height.lift B i,i,(S.next.h.succ_has _).mpr (.inr ⟨_,l,rfl⟩),S.next.h.has_tip,
    (S.next.h.old_below_tip _).mpr ⟨_,l,rfl⟩,
    S.h.successor_cut.trans (Height.cut_equiv S.next.h.inclusion ⟨l,rfl⟩)⟩

theorem stable (h : ¬ Covers .all μ (level H)) : ∃ T U V, CutOff μ T U V := by
  obtain ⟨S,a,b⟩ := extend H.next.next μ
  obtain ⟨G,k,g⟩ := larger_limit S
  obtain ⟨i,j,p,q,l,t⟩ := double_tip H
  by_contra n
  have d := no_stable (b.up k.1) g (Space.le_trans a k.1) n j q i p l
  obtain ⟨w,_,m⟩ := (finds_level (window_limit g q)).mp d
  apply h
  rw [level_eq (T:=H.next.next.atPoint i) t]
  exact ⟨w,trivial,m⟩

#print axioms no_stable
#print axioms stable
end GapStudy.ThreeSort.Local.Obj
