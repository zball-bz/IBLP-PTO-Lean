import ZThree.StackMap

/-!
One admitted family stores the matching of all names born at each
source time. The transition uses only earlier rows of that family.
-/
namespace GapStudy.ThreeSort.Local.Program
open Ledger Production Function View
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {H K : Height B}
    {X : Type} {Γ : Ctx M X} {V : X → M.R → Prop}
    {R : M.R → M.R → Prop} {p : List Clause} {F G J : M.F}
    {i j x y : M.R} {r : ℕ}

noncomputable section

def unpack (B : Alphabet M) (J : M.F) (i x y : M.R) :=
  B.edge J i (B.pair x y)

theorem union_def (B : Alphabet M) (d : One Γ V)
    {f : X → M.F} (u : Term Γ.fam f) :
    Two Γ (fun x => unionMap (V x) (unpack B (f x))) := by
  constructor
  intro Y Δ π m x y l k
  refine exR ?_
  intro Z Θ ρ n i t
  let v := m.trans n
  exact (d.test v t).and
    ((real t).edge B.toGround ((real (n.real l)).pair B.toGround (real (n.real k))) (v.fam u))

theorem below_visible (H : Height B) {x : X → M.R} (a : Term Γ.real x) :
    One Γ (fun w => below H (x w)) :=
  ⟨fun m _ t => (H.has_def t).and (H.lt_def t (m.real a))⟩

def pairStep (p : List Clause) (H K : Height B) (F G : M.F)
    (R : M.R → M.R → Prop) (J : M.F) (i z : M.R) :=
  ∃ j, R i j ∧ ∃ x y, B.pair x y = z ∧
    advance B p i j (prior H F i) (prior K G j) (unionMap (below H i) (unpack B J)) x y

def comparison (p : List Clause) (F G : M.F) {R : M.R → M.R → Prop}
    (a : Height.Initial H K R) : Recursion B.toGround where
  domain := H.has
  prior := H.lt
  dom_def := H.has_def
  prev_def := H.lt_def
  wf := H.wf
  step := pairStep p H K F G R
  step_def := by
    intro X Γ J i z t u v
    refine exR ?_
    intro Y Δ π m j l
    have i' := m.real u
    have d := advance_def B p (prior_def H (Term.const F) i')
      (prior_def K (Term.const G) l) (union_def B (below_visible H i') (m.fam t)) i' l
    refine (a.small i' l).and (exR ?_)
    intro Z Θ ρ n x k
    refine exR ?_
    intro S Λ σ e y w
    let g := n.trans e
    exact (B.pair_def (e.real k) w ((m.trans g).real v)).and (d.test g (e.real k) w)
  dep := by
    intro L N i _ h z
    have e : unionMap (below H i) (unpack B L) = unionMap (below H i) (unpack B N) := by
      funext x y
      exact propext (exists_congr fun j => and_congr_right fun l => h j l.1 l.2 _)
    unfold pairStep
    rw [e]

theorem decoded (a : Height.Initial H K R)
    (d : (comparison p F G a).Solves J) (m : R i j) :
    unpack B J i = advance B p i j (prior H F i) (prior K G j)
      (unionMap (below H i) (unpack B J)) := by
  funext x y
  apply propext
  refine (d _ (a.typed m).1 _).trans ?_
  constructor
  · rintro ⟨u,n,v,w,e,l⟩
    obtain rfl := a.same m n
    obtain ⟨rfl,rfl⟩ := B.pair_eq e
    exact l
  exact fun k => ⟨j,m,x,y,rfl,k⟩

theorem row_match (a : Height.Initial H K R) (s : Runs (instruction B p) H F)
    (t : Runs (instruction B p) K G) (d : (comparison p F G a).Solves J)
    (m : R i j) (v : View.Iso (prior H F i) (prior K G j)
      (unionMap (below H i) (unpack B J))) :
    StageMap H K (row B F) (row B G) (unpack B J) i j := by
  obtain ⟨u,w⟩ := a.typed m
  have P := s.earlier_good _ u
  have Q := t.earlier_good _ w
  have l := s.stratum_at u P
  have g := t.stratum_at w Q
  rw [s.equation_row u] at l
  rw [t.equation_row w] at g
  unfold StageMap
  rw [s.equation_row u,t.equation_row w]
  change Match (prior H F i) (prior K G j) _ _ _ (unpack B J i)
  rw [decoded a d m]
  exact (menu_map p v P Q).added v P Q (ready B p (prior_fixed _ _ _) P)
    (ready B p (prior_fixed _ _ _) Q) l g

end
#print axioms comparison
#print axioms row_match
end GapStudy.ThreeSort.Local.Program
