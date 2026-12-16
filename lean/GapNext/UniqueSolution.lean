import GapNext.OneClock

/-! At the first row of disagreement the restricted families coincide by
extensionality. This proves uniqueness even on external ill-founded clocks. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

open Local
open SetTree (Term)
variable {B : Local.Ground M} {I E : M.R} {p : Low} {F T : M.F}

theorem Solution.agree (c : Clock B I E) (h : Solution B I E p ρ F) (g : Solution B I E p ρ T)
    (i : M.N) (m : M.lower i I) (x : M.R) : Bit B F i x ↔ Bit B T i x := by
  let P := fun j => ∃ y, ¬(Bit B F j y ↔ Bit B T j y)
  have d : Simple (numCtx M) P := by
    refine exR ?_
    intro Y Δ π k y t
    exact ((Rich.bit_low B (Term.const F) (k.num (numId M)) t).iff
      (Rich.bit_low B (Term.const T) (k.num (numId M)) t)).neg
  obtain ⟨Z,e⟩ := d.realizeN B.low
  by_contra l
  obtain ⟨j,u,a,w⟩ := c.2.2.2 Z ⟨i,m,(e _).mpr ⟨_,l⟩⟩
  obtain ⟨v,r,f⟩ := h j u
  obtain ⟨s,b,t⟩ := g j u
  have eq : v=s := by
    apply M.fam_ext
    intro z
    rw [r,b]
    refine and_congr_left ?_
    rintro ⟨n,o,q,y,rfl⟩
    exact not_not.mp fun bad => w n o q ((e n).mpr ⟨y,bad⟩)
  obtain ⟨y,n⟩ := (e _).mp a
  subst s
  exact n ((f y).trans (t y).symm)

theorem unique (c : Clock B I E) (a : Clean B I F) (h : Solution B I E p ρ F)
    (b : Clean B I T) (g : Solution B I E p ρ T) : F=T := by
  apply M.fam_ext
  intro z
  constructor
  · intro l
    obtain ⟨i,x,m,rfl⟩ := a _ l
    exact (h.agree c g i m x).mp l
  intro l
  obtain ⟨i,x,m,rfl⟩ := b _ l
  exact (h.agree c g i m x).mpr l

def CanonicalSingle (B : Local.Ground M) :=
  ∀ r : M.R, Clock B (B.col r B.zero) (B.col r B.one) →
    ∀ (p : Low) (ρ : ThreeSort.Env M),
      ∃! F, Clean B (B.col r B.zero) F ∧ Solution B (B.col r B.zero) (B.col r B.one) p ρ F

theorem canonical_iff (B : Local.Ground M) : CanonicalSingle B ↔ Scheme B := by
  rw [←strict_iff]
  exact ⟨fun h r s p ρ => (h r s p ρ).exists,fun h r s p ρ => by
    obtain ⟨F,m,u⟩ := h r s p ρ
    exact ⟨F,⟨m,u⟩,fun _ v => unique s v.1 v.2 m u⟩⟩

theorem canonical_height (Q : Declared.Order) :
    Thin.Bare.proves RealGap.tw Q ↔ ∀ (M : ThreeSort.Model) (B : Local.Ground M),
       CanonicalSingle B → WO M Q := by
  rw [←exact_height,weak_wo]
  exact forall_congr' fun M => forall_congr' fun B => imp_congr_left (canonical_iff B).symm

#print axioms unique
#print axioms canonical_iff
#print axioms canonical_height
end GapStudy.GapNext.Weak

