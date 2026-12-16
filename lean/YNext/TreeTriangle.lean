import YNext.TreeRelations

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
theorem pull_block (t₀ : t≤M y r) (s₀ : M y b≤s)
    (h : Blocked ((G).leaves y) t s) : Blocked (F.leaves y) r b := by
  intro w m e
  have v : In G y (M y w) := mapped m
  exact (mono _ _ _ _ _).lt_iff_lt.mp
    (s₀.trans_lt (h _ v (t₀.trans_lt (mono _ _ _ _ _ e))))

omit p₀ in
theorem not_before (u : B y) (t₀ : t≤M y b) (s₀ : a≤s)
    (h : Blocked ((G).leaves y) t s) : a≤b := by
  by_contra! e
  rw [before e] at t₀
  have q : In G y a := info.mpr (.inl ⟨u,rfl⟩)
  exact s₀.not_gt (h a q (t₀.trans_lt e))

theorem joint (e : (G).arrow s x z) (q : (G).arrow t y z) (v : x<y)
    (h : Blocked ((G).leaves y) t s) : (G).arrow s x y ∧ (G).arrow s y z := by
  obtain ⟨b,g,_,u,_⟩ := prior q
  by_cases f : s=a
  · subst s
    have low : Blocked (F.leaves y) b a := by
      by_cases t₀ : B y
      · exact .prior (not_before t₀ u le_rfl h)
      exact pull_block u (keep (s:=a) t₀).le h
    have p := p₀.base.common (head e) g v low
    exact ⟨held p.1,held p.2⟩
  obtain ⟨r,w,p,j⟩ := p₀.real e f
  have k : r≤s := (weak _ _ _ _ _ _).trans_eq p.symm
  have f₀ : M y r≤s := by
    by_cases y₀ : B y
    · rcases lt_or_ge s a with l₀|l₀
      · rw [before (k.trans_lt l₀)];exact k
      have z₀ := p₀.sends y₀ g (not_before y₀ u l₀ h)
      exact ((act y₀).trans (act z₀).symm).trans j.symm |>.le
    rw [keep y₀];exact k
  obtain ⟨l,n⟩ := p₀.base.common w g v (pull_block u f₀ h)
  have r₀ : (G).arrow s x y := p ▸ longer l
  have j₀ : M x r=M y r := by
    by_cases b : r=a
    · subst r
      by_cases k : B x
      · exact (act k).trans (act (p₀.sends k l le_rfl)).symm
      exact (f (p.trans (keep k))).elim
    exact p₀.parallel l b
  exact ⟨r₀,(p.trans j₀).symm ▸ longer n⟩

theorem ordered : (G).Ordered := by
  refine ⟨?_,?_,fun _ _ _ => p₀.shape,fun _ _ _ _ => p₀.lower,
    fun _ _ _ _ => p₀.chained,fun _ _ _ _ _ => p₀.joint⟩
  · intro x s q v
    rcases info.mp v with ⟨m,e⟩|⟨r,u,d⟩
    · exact (p₀.base.positive q (p₀.valid m).2).trans_eq e.symm
    exact (p₀.base.positive q u).trans ((weak _ _ _ _ _ _).trans_eq d)
  intro x s q v
  rcases info.mp v with ⟨m,e⟩|⟨r,u,d⟩
  · exact e.trans_lt (p₀.base.bounded q (p₀.valid m).2)
  have t := p₀.base.bounded q u
  exact d.symm.trans_lt (((mono _ _ _ _ _ t).trans_eq (unchanged p₀.cap)))

#print axioms joint
#print axioms ordered

end Push
end
end YNext.TreeBook
