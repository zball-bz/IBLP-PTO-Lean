import ZThree.Sweep

/-! Uniform reading of the two ordinal cuts in the stability
argument. The available graph is quantified only inside the first
cut. The resulting predicate on height labels is low. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {D : Basis M} [Adequate D] {U : Scope D}
    {X : Type} {Γ : Ctx M X} {x y : X → M.R}
    {A S T : Space D} {μ : Obj D} {R : Obj D → Obj D → Prop}

theorem Link.pointwise (h : Link U R) (p : Term Γ.real x) (q : Term Γ.real y)
    (a : ∀ w, S.h.has (x w)) (b : ∀ w, T.h.has (y w)) :
    Simple Γ (fun w => R (ordinal (S.atPoint (x w))) (ordinal (T.atPoint (y w)))) := by
  obtain ⟨C,d⟩ := (h (Mark.left _) (Mark.right _)).small.cost
  obtain ⟨G,c,u⟩ := Space.common C S
  obtain ⟨V,l,m⟩ := Space.common G T
  have j := (point_address p a).up (Forward.fixed (Space.le_trans u l))
  have k := (point_address q b).up (Forward.fixed m)
  exact zero.mp (d (.const V) (.fixed (Space.le_trans c l)) (seen_two j k))

theorem Link.points (h : Link U R) (S T : Space D) (p : Real Γ x) (q : Term Γ.real y) :
    Simple Γ (fun w => S.h.has (x w) → T.h.has (y w) →
       R (ordinal (S.atPoint (x w))) (ordinal (T.atPoint (y w)))) := by
  refine p.use (P:=fun w z => S.h.has z → T.h.has (y w) →
    R (ordinal (S.atPoint z)) (ordinal (T.atPoint (y w)))) ?_
  intro Y Δ π n z k
  refine guardAll (S.h.has_def k) ?_
  intro Z Θ ρ l a
  refine guardAll (T.h.has_def ((n.trans l).real q)) ?_
  intro W Λ σ t b
  exact h.pointwise ((l.trans t).real k) (((n.trans l).trans t).real q) (fun w => a (σ w)) b

def Done (A G : Space D) (μ : Obj D) (i : M.R) :=
  ∀ j, A.h.has j → A.h.lt j i →
    Finds μ (ordinal (A.window G i)) (ordinal (A.atPoint j))

theorem done_def (A G : Space D) (μ : Obj D) :
    Simple (realCtx M) (fun i => A.h.has i → Done A G μ i) := by
  have w : Link .all (Finds μ) := fun p q => (constant μ).finds p q
  refine guardAll (A.h.has_def (realId M)) ?_
  intro X Γ π m a
  refine allR ?_
  intro Y Δ ρ n j t
  have i := (m.trans n).real (realId M)
  have h := w.points (A.lex G.next) A (post_def D.B i) t
  refine ((A.h.lt_def t i).imp h).congr ?_
  intro u
  have v := post_has G (a (ρ u))
  exact ⟨fun f q l => f l v q,fun f l _ q => f q l⟩

#print axioms done_def
end GapStudy.ThreeSort.Local.Obj
