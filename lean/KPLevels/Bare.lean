import KPLevels.Strict

/-! Every positive finite global bare block is available above
the actual first uncountable head. The multiplication certificate
orders the blocks as in the upstream definition. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open OmegaY.PTO.Gap.Thin.Bare

namespace KP
variable (M : KP V) [Nonempty U]
include M

theorem strict_at (l : Constructible Truth.checks V)
    (r : RealLevel V a z) (o : Head.Ord V c) (s : Sub V a c)
    (e : ¬Levels.Vacant V c ∧ ¬∃u, Levels.Before V u c) :
    ∃g t, Strict V c g t ∧ Anchor V a z c g t := by
  obtain ⟨H⟩ := M.with_omega
  obtain ⟨f,j⟩ := r
  obtain ⟨t,k,h⟩ := M.realLevel_exists l o
  obtain ⟨g,d⟩ := M.open_cut k c
  refine ⟨g,t,d.strict h e,?_⟩
  by_cases m : a=c
  · subst c
    exact .inl ⟨rfl,(Levels.History.kp_unique H h j).2⟩
  have v := M.below j.1 o s m
  have same := Levels.History.kp_coherent H j h (i:=a) (.inr rfl) (.inl v)
  obtain ⟨u,y,k⟩ := j.2.2.2.2
  exact .inr ⟨u,y,(d.same v _ _ _).mp ((same _ _ _).mp k)⟩

theorem global (l : Constructible Truth.checks V) (H : HeadData V)
    (q : FirstUncountable V H.height H.omega)
    (r : RealLevel V H.height H.carrier) (k : ℕ) : Global H (k+1) := by
  let K : Core V := ⟨M,H.omega,H.least⟩
  obtain ⟨b,m⟩ := K.numeral_exists (k+1)
  have num := K.tag _ m
  have o := PairLex.member_ord K.ord num
  obtain ⟨c,p,s⟩ := M.multiply q.1 o
  have t : ∃u, Mem V u b := by
    obtain ⟨u,_,v⟩ := m
    exact ⟨u,(v _).mpr (.inr rfl)⟩
  obtain ⟨g,z,e,h⟩ := M.strict_at l r p.2.2.1 (s t) (q.times_limit M H.least p (s t))
  exact ⟨b,c,g,z,m,p,e,h⟩

theorem global_head (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (q : FirstUncountable V a w) (r : RealLevel V a z) :
    ∃G : Bare.Ground (nameHead V w a z), G.carrier=z ∧ G.height=a ∧ G.omega=w ∧
      ∀k, Global G.toHeadData (k+1) := by
  obtain ⟨G,h,v,t⟩ := M.named_ground l n q r
  refine ⟨G,h,v,t,?_⟩
  apply (M.retag w a z).global (tag_constructible l w a z)
  · rw [v,t]
    exact q
  rw [h,v]
  exact r

theorem bare_blocks (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (q : FirstUncountable V a w) (r : RealLevel V a z) :
    ∀k, ∀p ∈ Bare.plus (k+1), Valid (nameHead V w a z) (fun _ => True) p := by
  obtain ⟨G,_,_,_,h⟩ := M.global_head l n q r
  intro k
  exact (Bare.plus_models (k+1)).mpr ⟨G,h k⟩

#print axioms global
#print axioms global_head
#print axioms bare_blocks
end KP
end
end GapStudy.Separation
