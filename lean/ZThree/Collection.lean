import ZThree.Unlimited

/-!
The common bound at the unbounded top, and the uniform collection
step for both ways of obtaining a working universe.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D]
    {μ a : Obj D} {r : ℕ} {W : Scope D} {S T U V : Space D}

def OpenTop (μ : Obj D) := ∀ S : Space D, Covers .all μ (level S)

theorem OpenTop.sweep (h : OpenTop μ) (x : Obj D) : ∃ g, Sweep μ x g := by
  obtain ⟨S,i,rfl⟩ := rep x
  obtain ⟨g,_,t⟩ := h S
  exact ⟨_,Sweep.level (y:=place S i) t ⟨i,rfl⟩⟩

theorem OpenTop.collect (h : OpenTop μ) (t : LevelCA M (r+1))
    (s : Rules (D:=D) .all r) : Collection (D:=D) .all r := by
  intro R a p _
  obtain ⟨A,i,e⟩ := rep (product a μ)
  have v : Inside A (product a μ) := ⟨i,e⟩
  have d := segment_cost s p a μ
  obtain ⟨B,u⟩ := d.restrict_bound t A
    (fun _ _ _ _ _ _ e f => segment_unique e f)
  refine ⟨level B,trivial,?_⟩
  rintro x m ⟨y,_,e⟩
  obtain ⟨g,q⟩ := h.sweep y
  have l : ∃ w, Enriched μ R x w :=
    ⟨pair y g,y,(before_pair _ _).1,g,(before_pair _ _).2,rfl,q,e⟩
  obtain ⟨w,k⟩ := selected t (enriched_grade s p μ) l
  obtain ⟨z,_,f,_,rfl,b,r⟩ := k.1
  refine ⟨z,(mem_level _ _).mpr ?_,r⟩
  by_contra n
  refine no_self _ (u _ (ordinal_ord B) ?_)
  intro o a'
  have ord := ((mem_ordinal _ _).mp a').1
  have w' := outside_before ord n
  obtain ⟨j,hj,tj⟩ := b.1 _ w'
  exact ⟨_,v.down ((pair_mem_product _ _ _ _).mpr ⟨m,hj⟩),_,m,_,hj,rfl,_,k,
    point_pair.mpr ⟨w',tj⟩⟩

inductive Branch (μ : Obj D) : Scope D → Prop
  | openTop (h : OpenTop μ) : Branch μ .all
  | cut {T U V : Space D} (h : CutOff μ T U V) (m : Pool μ) :
      Branch μ (.atLimit T (h.limit m))

theorem Branch.collect (h : Branch μ W) (t : LevelCA M (r+1))
    (s : Rules W r) : Collection W r := by
  cases h with
  | openTop k => exact k.collect t s
  | cut k m => exact fun _ _ p v => k.grade_collect m p v

theorem target (a : Obj D) :
    ∃ μ W, Pool μ ∧ Branch μ W ∧ W.has μ ∧ W.has a := by
  obtain ⟨S,j,e⟩ := rep a
  obtain ⟨G,k,l⟩ := larger_limit S
  have w := level_pool l
  have v : mem a (level G) := (mem_level _ _).mpr (Inside.up ⟨j,e⟩ k.1)
  by_cases h : OpenTop (level G)
  · exact ⟨_,.all,w,.openTop h,trivial,trivial⟩
  unfold OpenTop at h
  obtain ⟨H,n⟩ := not_forall.mp h
  obtain ⟨T,U,V,b⟩ := stable n
  have u := level_lower b.above
  exact ⟨_,_,w,.cut b w,u,u.down v⟩

#print axioms OpenTop.collect
#print axioms Branch.collect
#print axioms target
end GapStudy.ThreeSort.Local.Obj
