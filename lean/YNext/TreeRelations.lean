import YNext.TreePush

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open Row (bump)
namespace Push
variable (p₀ : Push F K c a l)
local notation "G" => extend F c a l
local notation "M" => move F c a l
local notation "B" => Branch F c a
include p₀


omit p₀ in
theorem before (h : s<a) : M x s=s := by
  by_cases b : B x
  · rw [act b,skip_low h]
  exact keep b

omit p₀ in
theorem unchanged (h : bump a (l+1)≤s) : M x s=s := by
  by_cases b : B x
  · rw [act b,skip_reset h]
  exact keep b

omit p₀ in
theorem weak (F : Frame) (c : ℕ) (a : Row) (l x : ℕ) (s : Row) :
    s≤move F c a l x s := by
  unfold move;split
  · exact skip_incr _ _ _
  exact le_rfl

omit p₀ in
theorem source_leaf (t : In F x a) : In G x a := by
  by_cases h : B x
  · exact info.mpr (.inl ⟨h,rfl⟩)
  exact info.mpr (.inr ⟨_,t,keep h⟩)

theorem parallel (e : F.arrow s x y) (u : s≠a) : M x s=M y s := by
  rcases lt_or_gt_of_ne u with q|q
  · rw [before q,before q]
  by_cases b : B x
  · rw [act b,act (p₀.sends b e q.le)]
  by_cases h : B y
  · have z := p₀.outside h b e q
    rw [unchanged z,unchanged z]
  rw [keep b,keep h]

theorem real (e : (G).arrow s x y) (u : s≠a) :
    ∃ t, F.arrow t x y ∧ s=M x t ∧ s=M y t := by
  obtain ⟨t,r,_,_,d⟩ := prior e
  obtain rfl := d.resolve_left u
  refine ⟨t,r,rfl,?_⟩
  by_cases n : t=a
  · subst t
    by_cases b : B x
    · rw [act b,act (p₀.sends b r le_rfl)]
    exact (u (keep b)).elim
  exact p₀.parallel r n

theorem shape (e : (G).arrow s x y) :
    x<y ∧ y<F.width ∧ In G x s ∧ In G y s := by
  by_cases u : s=a
  · subst s
    obtain ⟨b,c,d,f⟩ := p₀.base.shape (head e)
    exact ⟨b,c,source_leaf d,source_leaf f⟩
  obtain ⟨t,r,v,w⟩ := p₀.real e u
  obtain ⟨b,c,d,f⟩ := p₀.base.shape r
  exact ⟨b,c,v.symm ▸ mapped d,w.symm ▸ mapped f⟩

theorem lower (e : (G).arrow s x y) (v : In G x t) (h : t≤s) : (G).arrow t x y := by
  obtain ⟨r,q,_,w,_⟩ := prior e
  rcases info.mp v with ⟨m,et⟩|⟨t,h₀,rfl⟩
  · subst t
    have d : a≤r := by
      by_contra! d
      rw [before d] at w
      exact d.not_ge (h.trans w)
    exact held (p₀.base.lower q (p₀.valid m).2 d)
  exact longer (p₀.base.lower q h₀ ((mono F c a l x).le_iff_le.mp (h.trans w)))

theorem chained (e : (G).arrow s x y) (q : (G).arrow s y z) :
    (G).arrow s x z := by
  by_cases u : s=a
  · subst s;exact held (p₀.base.chain (head e) (head q))
  obtain ⟨w,d,h,j⟩ := p₀.real e u
  obtain ⟨t,b,g,_⟩ := p₀.real q u
  have eq := (mono F c a l y).injective (j.symm.trans g)
  subst t;rw [h];exact longer (p₀.base.chain d b)

#print axioms chained
#print axioms lower

end Push
end
end YNext.TreeBook
