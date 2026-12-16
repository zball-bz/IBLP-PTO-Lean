import KPLevels.Elementary

/-! Compile an existential request from a fixed first-order
subformula and the finite tuple of its current parameters. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open OneY.PairPTO.ACA.Second.Formula Parse

def frame (c : U) (σ : ℕ → U) (j : ℕ) :=
  if j=13 then c else if j=8 then σ 1 else if j=0 then σ 0 else σ (j-16)

def InFrame (V : Relation U) (c : U) (q : Formula) (σ : ℕ → U) :=
  EdgeCode.Sat V (HeadTest.form q) (frame c σ)

theorem in_frame (q : Formula) (m : Matrix false q) (σ : ℕ → Inside V c) :
    InFrame V c q (fun i => (σ i).val) ↔ EdgeCode.Sat (inner V c) q σ := by
  refine Levels.History.form_inner (σ:=σ) (τ:=frame c (fun i => (σ i).val)) m rfl ?_
  intro j
  by_cases e : j=0
  · subst j;rfl
  by_cases f : j=1
  · subst j;rfl
  simp (disch:=omega) [frame,HeadTest.slot,e,f]

theorem check_frame (q : Formula) (c : U) {σ : ℕ → X → U} (v : ∀ i, Term Γ (σ i)) :
    Def V Γ (fun z => InFrame V c q (fun i => σ i z)) := by
  refine ⟨_,HeadTest.small q,fun j z => frame c (fun i => σ i z) j,?_,fun _ => Iff.rfl⟩
  intro j
  by_cases e : j=13
  · subst j;exact .const _
  by_cases f : j=8
  · subst j;exact v 1
  by_cases g : j=0
  · subst j;exact v 0
  simp only [frame,e,f,g,if_false]
  exact v _

def Packed (V : Relation U) (c : U) (σ : ℕ → U) : ℕ → U → Prop
  | 0, _ => True
  | n+1, p => Mem V (σ n) c ∧ ∃ t, Mem V t c ∧ Graph.Pair V p (σ n) t ∧ Packed V c σ n t

theorem Elementary.pack (e : Elementary V c d) (σ : ℕ → U)
    (l : ∀i, Mem V (σ i) d) (n : ℕ) : ∃ p, Mem V p d ∧ Packed V c σ n p := by
  induction n with
  | zero => exact ⟨_,l 0,trivial⟩
  | succ n ih =>
    obtain ⟨t,r,s⟩ := ih
    obtain ⟨p,m,k⟩ := e.pair _ (l n) _ r
    exact ⟨p,m,e.sub _ (l n),t,e.sub _ r,k,s⟩

def Unpack (V : Relation U) (c : U) (q : Formula) (i : ℕ) (z : U) :
    ℕ → U → (ℕ → U) → Prop
  | 0, _, σ => InFrame V c q (update σ i z)
  | n+1, p, σ => ∃x, Mem V x c ∧ ∃y, Mem V y c ∧ Graph.Pair V p x y ∧
      Unpack V c q i z n y (update σ n x)

theorem check_unpack [Nonempty U] (c : U) (q : Formula) (i : ℕ) (n : ℕ)
    (u : Term Γ f0) (v : Term Γ f1) {σ : ℕ → X → U} (w : ∀j, Term Γ (σ j)) :
    Def V Γ (fun z => Unpack V c q i (f0 z) n (f1 z) (fun j => σ j z)) := by
  induction n generalizing X with
  | zero =>
    apply check_frame (σ:=fun j z => update (fun k => σ k z) i (f0 z) j)
    intro j
    by_cases e : j=i
    · subst j;simp only [update_self];exact u
    simp only [update_of_ne e];exact w _
  | succ n ih =>
    simp only [Unpack]
    apply dSome (.const _)
    apply dSome (.const _)
    apply Def.and
    · kp_form
    exact ih ((u.fst id).fst id) (.snd _ _)
      (σ:=fun j z => update (fun k => σ k z.1.1) n z.1.2 j) (fun j => by
        by_cases e : j=n
        · subst j;simp only [update_self];exact (Term.snd _ _).fst id
        simp only [update_of_ne e];exact ((w _).fst id).fst id)

theorem Packed.unpack {σ : ℕ → U} {n : ℕ} (h : Packed V c σ n p) (q : Formula)
    (i : ℕ) (z : U) (τ : ℕ → U) : Unpack V c q i z n p τ ↔
      InFrame V c q (update (fun j => if j<n then σ j else τ j) i z) := by
  induction n generalizing p τ with
  | zero => simp [Unpack]
  | succ n ih =>
    obtain ⟨a,t,b,k,x⟩ := h
    have e : (fun j => if j<n then σ j else update τ n (σ n) j) =
        (fun j => if j<n+1 then σ j else τ j) := by
      funext j
      by_cases p : j=n
      · subst j;simp
      simp only [update_of_ne p]
      split_ifs <;> first | rfl | omega
    have l := ih x (update τ n (σ n))
    rw [e] at l
    refine Iff.trans ?_ l
    constructor
    · rintro ⟨u,_,v,_,r,s⟩
      obtain ⟨rfl,rfl⟩ := r.injective k
      exact s
    exact fun y => ⟨_,a,t,b,k,y⟩

#print axioms Packed.unpack
end
end GapStudy.Separation
