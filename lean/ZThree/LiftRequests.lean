import ZThree.MenuMap

/-! Matching of new representatives, including the least-description
condition. Equal labels in one history are matched to equal labels
in the other, and all previously occupied slots remain fixed. -/
namespace GapStudy.ThreeSort.Local
open Production View
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {S T A D : View M}
    {x y z u v w i j : M.R} {R W : M.R → M.R → Prop}

def Raised (B : Alphabet M) (i j : M.R) (S T A D : View M) (W : M.R → M.R → Prop)
    (x y : M.R) :=
  ∃ a b, Tag B S A i x a ∧ Tag B T D j y b ∧ W a b

theorem Match.added (h : View.Iso S T R) (m : Match S T A D R W)
    (s : View.Good B S) (t : View.Good B T) (a : Ready B S A) (d : Ready B T D)
    (u : Stratum B S (Added B S A i)) (v : Stratum B T (Added B T D j)) :
    Match S T (Added B S A i) (Added B T D j) R (Raised B i j S T A D W) := by
  constructor
  · constructor
    · rintro x _ ⟨_,_,k,_⟩
      exact ⟨_,k⟩
    · rintro _ y ⟨_,_,_,l,_⟩
      exact ⟨_,l⟩
    · rintro x ⟨p,f⟩
      obtain ⟨q,l⟩ := m.forth _ f.2.1
      exact ⟨_,p,q,f,tag_pair (m.fresh h s t a d l f.2) _ _,l⟩
    · rintro y ⟨q,f⟩
      obtain ⟨p,l⟩ := m.back _ f.2.1
      exact ⟨_,p,q,tag_pair (m.reverse.fresh h.reverse t s d a l f.2) _ _,f,l⟩
    rintro x y z w ⟨p,q,g,l,e⟩ ⟨p',q',f,r,k⟩
    constructor
    · rintro rfl
      obtain rfl := (tag_unique g f).2
      obtain rfl := m.single e k
      exact l.1.symm.trans r.1
    rintro rfl
    obtain rfl := (tag_unique l r).2
    obtain rfl := m.inject e k
    exact g.1.symm.trans f.1
  · rintro x y z w k ⟨p,q,g,l,e⟩
    exact (tag_mem g).trans ((m.edge _ _ _ _ k e).trans (tag_mem l).symm)
  rintro x y z w ⟨p,q,g,l,e⟩ ⟨p',q',f,r,k⟩
  exact (tag_order_of_new g f u.away).trans
    ((m.order _ _ _ _ e k).trans (tag_order_of_new l r v.away).symm)

namespace Program
variable {X : Type} {Γ : Ctx M X} {V U : X → View M}
    {f : X → M.R → M.R → Prop} {a b : X → M.R} {m : X → M.N}

theorem arg_def (B : Alphabet M) (s : Visible Γ V) (t : Visible Γ U) (h : Two Γ f) :
    Two Γ (fun x => Arg B (V x) (U x) (f x)) := by
  constructor
  intro Y Δ π r x y l k
  refine (h.test r l k).or (Simple.and (Simple.neg (exR ?_)) (Simple.and (Simple.neg (exR ?_))
    ((Simple.eqR l (Term.const _)).and (Simple.eqR k (Term.const _)))))
  · intro Z Θ ρ u z v
    exact s.has.test (r.trans u) v
  intro Z Θ ρ u z v
  exact t.has.test (r.trans u) v

theorem label_expr (B : Alphabet M) (j : Term Γ.num m) (k : Term Γ.real a) (l : Term Γ.real b) :
    Real Γ (fun x => label B (m x) (a x) (b x)) :=
  ((num j).numeral B.toGround).pair B.toGround ((real k).pair B.toGround (real l))

theorem rename_def (B : Alphabet M) (s : Visible Γ V) (t : Visible Γ U) (h : Two Γ f) :
    Two Γ (fun x => Rename B (V x) (U x) (f x)) := by
  constructor
  intro Y Δ π r q w l k
  refine exN ?_
  intro Z Θ ρ u i c
  refine exR ?_
  intro P Λ σ d x a
  refine exR ?_
  intro Q Ξ τ e y b
  refine exR ?_
  intro S Φ α n X p
  refine exR ?_
  intro T Ψ β o Y v
  let g := n.trans o
  let f := e.trans g
  let j := d.trans f
  let m := u.trans j
  let z := r.trans m
  have i' := j.num c
  have x' := f.real a
  have y' := g.real b
  have X' := o.real p
  have q' := (label_expr B i' x' y').graph _ (Map.refl _) (m.real l)
  have w' := (label_expr B i' X' v).graph _ (Map.refl _) (m.real k)
  have v' := arg_def B s t h
  exact q'.and (w'.and ((v'.test z x' X').and (v'.test z y' v)))

def advance (B : Alphabet M) (p : List Clause) (i j : M.R) (S T : View M)
    (R : M.R → M.R → Prop) :=
  Raised B i j S T (run B p S) (run B p T) (Rename B S T R)

theorem advance_def (B : Alphabet M) (p : List Clause) (s : Visible Γ V)
    (t : Visible Γ U) (h : Two Γ f) (k : Term Γ.real a) (l : Term Γ.real b) :
    Two Γ (fun x => advance B p (a x) (b x) (V x) (U x) (f x)) := by
  constructor
  intro Y Δ π m x y r g
  refine exR ?_
  intro Z Θ ρ n q u
  refine exR ?_
  intro S Λ σ v w d
  let e := n.trans v
  let z := m.trans e
  exact (tag_def B (s.comp z) ((visible B p s).comp z) (z.real k) (e.real r) (v.real u)).and
    ((tag_def B (t.comp z) ((visible B p t).comp z) (z.real l) (e.real g) d).and
      ((rename_def B s t h).test z (v.real u) d))

#print axioms Match.added
#print axioms advance_def
end Program
end GapStudy.ThreeSort.Local
