import KPLevels.Hereditary

/-! Apply condensation with every member of a countable
transitive set already in the hull. The ending level, the
history itself and its index then belong to a countable
transitive set. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem Core.early_member (H : Core V) [Nonempty U] (l : Constructible Truth.checks V)
    (y : Hered V H.omega x) : ∃ i g z, Levels.History.Runs V i g z ∧ Mem V x z ∧
      Hered V H.omega i ∧ Hered V H.omega g ∧ Hered V H.omega z := by
  obtain ⟨t,F,t0,j,P⟩ := y
  obtain ⟨i,g,z,h,k⟩ := covers_level l x
  obtain ⟨c,s,w0,i0,g0,r0⟩ := H.ready i g t
  obtain ⟨_,_,e0⟩ := h.2.2.2.2
  have z0 := (row_coords s.1 g0 e0).2.1
  obtain ⟨S,q⟩ := reflect_list V c (Levels.Syntax.history_matrix Truth.checks)
  obtain ⟨d,u,e,w1,num,m,n,r,_,f,U0⟩ :=
    H.small_core l s w0 i0 g0 z0 r0 (Request.range V t F :: S)
  have sub := Request.range_sub (U0 _ (.head _)) (s.1 _ r0) num P
  obtain ⟨b,G,K⟩ := H.kp.collapse d
  have b0 := K.val (K.fixed H.kp H.ord num w1 (fun _ l => l))
  have p := K.elements H.kp t0 sub _ j
  obtain ⟨i',i1⟩ := (K.domain i).mp m
  obtain ⟨g',g1⟩ := (K.domain g).mp n
  obtain ⟨z',z1⟩ := (K.domain z).mp r
  have hist := K.history H e s w0 b0 q (fun _ m => U0 _ (.tail _ m)) i1 g1 z1 h
  obtain ⟨f',l0⟩ := K.small H.kp H.ord f (a:=b) (fun _ v => v)
  have small (x) (v : Mem V x b) : Hered V H.omega x := ⟨b,f',K.trans,v,l0⟩
  exact ⟨i',g',z',hist,K.push p z1 k,small _ (K.val i1),small _ (K.val g1),small _ (K.val z1)⟩

theorem KP.hered_in_level (M : KP V) [Nonempty U] (l : Constructible Truth.checks V)
    (n : Head.Omega V w) (q : FirstUncountable V a w) (e : RealLevel V a z)
    (m : Hered V w x) : Mem V x z := by
  let H : Core V := ⟨M,w,n⟩
  obtain ⟨i,g,y,h,t,k,_,_⟩ := H.early_member l m
  obtain ⟨f,w0⟩ := k.counted
  obtain ⟨s,u⟩ := e
  obtain ⟨v,j,p⟩ := u.2.2.2.2
  have small := q.below M h.1 w0
  obtain ⟨d,b,r⟩ := h.2.2.2.2
  have same := Levels.History.kp_coherent H h u (i:=i) (.inr rfl) (.inl small)
  have lim := (u.2.2.2.1 _ _ _ _ p).2.2.2.2.1
  exact (lim (q.limit M n) x).mpr ⟨i,small,y,d,b,(same _ _ _).mp r,t⟩

#print axioms Core.early_member
#print axioms KP.hered_in_level
end
end GapStudy.Separation
