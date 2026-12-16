import YNext.TreeAlign

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

open Row (bump)
namespace Align
variable (p₀ : Align F H K c u b a)
include p₀

theorem advance (l : a<b) :
    ∃ G t, a<t ∧ Nonempty (Align F G K c u b t) := by
  obtain ⟨j,e,w,h⟩ := p₀.transfer l
  have split (s) (q : In F u s) (m : s≤bump a j) : s≤a ∨ s=bump a j :=
    or_iff_not_imp_left.mpr fun n => le_antisymm m (e.stop q (lt_of_not_ge n))
  by_cases q : In H c (bump a j)
  · refine ⟨H,bump a j,Row.lt_bump _ _,
      ⟨p₀.orig,p₀.edge,p₀.edit,h,w,?_,p₀.rows,p₀.paid.later (Row.lt_bump _ _).le,.pass p₀.script e q⟩⟩
    intro s
    constructor
    · intro t
      exact ((p₀.data _).mp t).imp_right fun r => ⟨r.1,r.2.trans (Row.lt_bump _ _).le⟩
    rintro (r|⟨r,t⟩)
    · exact p₀.kept r
    rcases split s r t with y|y
    · exact (p₀.data _).mpr (.inr ⟨r,y⟩)
    exact y.symm ▸ q
  have v := p₀.available e w q
  have y : ∀ r, Select F c a r → Select F c (bump a j) r := by
    intro r t
    refine ⟨t.leaf,t.le.trans (Row.lt_bump _ _).le,fun s z m => ?_⟩
    have g := p₀.kept z
    exact lt_of_le_of_ne (p₀.quiet e w g (t.maximal _ z m)) (fun p => q (p.symm ▸ g))
  refine ⟨extend H c a j,bump a j,Row.lt_bump _ _,
    ⟨p₀.orig,p₀.edge,p₀.edit.thenDo (.step le_rfl v),h,w,?_,?_,
      v.credit p₀.paid (fun _ t u => e.stop t u),.add p₀.script e q v⟩⟩
  · intro s
    rw [v.master,p₀.data]
    constructor
    · rintro ((z|⟨z,u⟩)|rfl)
      · exact .inl z
      · exact .inr ⟨z,u.trans (Row.lt_bump _ _).le⟩
      exact .inr ⟨h,le_rfl⟩
    rintro (z|⟨z,u⟩)
    · exact .inl (.inl z)
    exact (split s z u).imp_left (fun t => .inr ⟨z,t⟩)
  intro s t
  rcases v.master.mp t with n|rfl
  · obtain ⟨r,g,x⟩ := p₀.rows _ n
    exact ⟨r,g,fun z => (v.source_edge n).trans (x z)⟩
  obtain ⟨r,g,x⟩ := p₀.rows _ p₀.present
  exact ⟨r,y r g,fun z => v.echo.trans (x z)⟩

omit p₀ in
theorem finish {H : Frame} {a : Row} (p : Align F H K c u b a) :
    ∃ G, Nonempty (Align F G K c u b b) := by
  rcases p.bound.lt_or_eq with l|e
  · obtain ⟨G,t,y,⟨q⟩⟩ := p.advance l
    have v : (F.leaves u).filter (t<·) ⊂ (F.leaves u).filter (a<·) := by
      constructor
      · intro z e
        obtain ⟨m,r⟩ := Finset.mem_filter.mp e
        exact Finset.mem_filter.mpr ⟨m,y.trans r⟩
      exact fun k => (Finset.mem_filter.mp (k (Finset.mem_filter.mpr ⟨q.here,y⟩))).2.false
    have w := Finset.card_lt_card v
    exact finish q
  exact ⟨H,⟨e ▸ p⟩⟩
termination_by ((F.leaves u).filter (a<·)).card

omit p₀ in
theorem prepare (p : Strict F K) (v : F.arrow b c u) :
    ∃ G, Nonempty (Align F G K c u b b) := (Align.begin p v).finish

end Align
#print axioms Align.prepare
end
end YNext.TreeBook
