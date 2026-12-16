import KPLevels.Condense

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse

def histEnv (i g z : U) (j : ℕ) := if j=0 then i else if j=1 then g else z

theorem Core.test_history (H : Core V) [Nonempty U] (w0 : Mem V H.omega c) (v : SafeHull V c)
    (i g z : Inside V c) : EdgeCode.Sat (inner V c) (Levels.history Truth.checks) (histEnv i g z)
      ↔ Levels.History.Runs V i.val g.val z.val :=
  (Levels.history_real (σ:=histEnv i g z) (Truth.checked (inner V c))).trans (H.history w0 v i g z)

theorem Collapse.history (H : Core V) [Nonempty U] (e : Elementary V c d)
    (K : Collapse V d b f) (s : SafeHull V c) (w0 : Mem V H.omega c) (w1 : Mem V H.omega b)
    {S : List (Request V)} (q : Reflects V c (Levels.history Truth.checks) S) (m : Meets V c d S)
    (i0 : Graph.Entry V f i u) (g0 : Graph.Entry V f g v) (z0 : Graph.Entry V f z t)
    (r : Levels.History.Runs V i g z) : Levels.History.Runs V u v t := by
  let σ : ℕ → Inside V d := histEnv ⟨i,K.dom i0⟩ ⟨g,K.dom g0⟩ ⟨z,K.dom z0⟩
  let τ : ℕ → Inside V b := histEnv ⟨u,K.val i0⟩ ⟨v,K.val g0⟩ ⟨t,K.val z0⟩
  have h : Collapse.Correspond V f σ τ := by
    intro j
    by_cases l : j=0
    · subst j;exact i0
    by_cases n : j=1
    · subst j;exact g0
    simp only [σ,τ,histEnv,l,n,if_false];exact z0
  have same : embed e σ = histEnv ⟨i,e.sub _ (K.dom i0)⟩ ⟨g,e.sub _ (K.dom g0)⟩
      ⟨z,e.sub _ (K.dom z0)⟩ := by
    funext j
    unfold embed histEnv σ
    unfold histEnv
    split <;> first | rfl | (split <;> rfl)
  have a := q d e m σ
  rw [same] at a
  have l := (H.test_history w0 s ⟨i,e.sub _ (K.dom i0)⟩ ⟨g,e.sub _ (K.dom g0)⟩
    ⟨z,e.sub _ (K.dom z0)⟩).mpr r
  exact (H.test_history w1 (K.safe e) ⟨u,K.val i0⟩ ⟨v,K.val g0⟩ ⟨t,K.val z0⟩).mp
    ((K.transfer H.kp e (Levels.Syntax.history_matrix _) h).mp (a.mp l))

theorem FirstUncountable.below (q : FirstUncountable V a w) (M : KP V) [Nonempty U]
    (o : Head.Ord V i) (e : Injection V i w f) : Mem V i a := by
  rcases M.compare o q.1 with m|rfl|m
  · exact m
  · exact (q.2.1 ⟨_,e⟩).elim
  have k : Sub V a i := o.1 _ m
  exact (q.2.1 ⟨f,fun _ t => e.1 _ (k _ t),
    fun _ t _ _ p r => e.2.1 (k _ t) p r,e.2.2⟩).elim

theorem Core.early_real (H : Core V) [Nonempty U] (l : Constructible Truth.checks V)
    (y : Sub V r H.omega) : ∃ i g z f, Levels.History.Runs V i g z ∧ Mem V r z ∧
      Injection V i H.omega f := by
  obtain ⟨i,g,z,t,p⟩ := covers_level l r
  obtain ⟨c,s,w0,i0,g0,z0⟩ := H.ready i g z
  obtain ⟨S,q⟩ := reflect_list V c (Levels.Syntax.history_matrix Truth.checks)
  obtain ⟨d,h,e,w1,num,m,n,k,j,f,r0⟩ :=
    H.small_core l s w0 i0 g0 z0 (s.1 _ z0 _ p) S
  obtain ⟨b,F,K⟩ := H.kp.collapse d
  have b0 := K.val (K.fixed H.kp H.ord num w1 (fun _ t => t))
  have u := K.fixed H.kp H.ord num j y
  obtain ⟨i',i1⟩ := (K.domain i).mp m
  obtain ⟨g',g1⟩ := (K.domain g).mp n
  obtain ⟨z',z1⟩ := (K.domain z).mp k
  have hist := K.history H e s w0 b0 q r0 i1 g1 z1 t
  obtain ⟨f',l0⟩ := K.small H.kp H.ord f (K.trans _ (K.val i1))
  exact ⟨i',g',z',f',hist,K.push u z1 p,l0⟩

#print axioms Collapse.history
#print axioms Core.early_real
end
end GapStudy.Separation
