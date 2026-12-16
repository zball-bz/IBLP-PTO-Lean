import KPLevels.HeadCoverage

/-! In KP + V=L the actual L_a at the first uncountable ordinal
is exactly the class of hereditarily countable objects. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem Injection.comp (p : Injection V b a f) (q : Injection V a w g)
    (M : KP V) [Nonempty U] : ∃h, Injection V b w h := by
  let R := fun x z => Mem V z w ∧ ∃y, Mem V y a ∧ Graph.Entry V f x y ∧ Graph.Entry V g y z
  refine M.inject (R:=R) (E1.bounded (by unfold R;kp_form)) ?_ ?_ (fun _ _ _ t => t.1) ?_
  · intro x m
    obtain ⟨y,n,k⟩ := p.1 _ m
    obtain ⟨z,v,e⟩ := q.1 _ n
    exact ⟨z,v,y,n,k,e⟩
  · rintro x m z t ⟨_,y,n,r,u⟩ ⟨_,y',_,r',v⟩
    obtain rfl := p.2.1 m r r'
    exact q.2.1 n u v
  rintro x x' z _ _ ⟨_,y,_,r,u⟩ ⟨_,y',_,r',v⟩
  obtain rfl := q.2.2 _ _ _ u v
  exact p.2.2 _ _ _ r r'

theorem KP.small_stage (M : KP V) [Nonempty U] (n : Head.Omega V w)
    (r : Levels.History.Runs V i g z) (h : Injection V i w f)
    (m : Mem V x z) : Hered V w x := by
  let H : Core V := ⟨M,w,n⟩
  obtain ⟨c,s,w0,i0,g0,_⟩ := H.ready i g z
  let R : Resource V c g := ⟨H,s,w0,g0,i,z,r⟩
  obtain ⟨a,k,l,u,v,t,⟨T⟩⟩ := M.ceiling n r.1 h
  have h0 : Mem V a c := by
    rcases l with rfl|rfl
    · exact w0
    exact i0
  obtain ⟨b,p⟩ := R.rows_union
  obtain ⟨j,q⟩ := R.tree T
  obtain ⟨d,e⟩ := M.range_of a c j
  have y := q.letters u (s.1 _ h0) e
  obtain ⟨tr,sub⟩ := y.total r v p
  obtain ⟨Y⟩ := q.label e sub
  have o : Head.Ord V a := by
    rcases l with rfl|rfl
    · exact M.omega_ord n
    exact r.1
  obtain ⟨_,b0⟩ := Y.pin M o
  obtain ⟨f',k0⟩ := b0.comp t M
  obtain ⟨_,_,row⟩ := r.2.2.2.2
  exact ⟨b,f',tr,(p _).mpr ⟨_,_,_,_,row,m⟩,k0⟩

theorem KP.level_hered (M : KP V) [Nonempty U] (n : Head.Omega V w)
    (q : FirstUncountable V a w) (e : RealLevel V a z) (m : Mem V x z) : Hered V w x := by
  obtain ⟨g,h⟩ := e
  obtain ⟨_,_,v⟩ := h.2.2.2.2
  have lim := (h.2.2.2.1 _ _ _ _ v).2.2.2.2.1
  obtain ⟨i,l,b,_,_,p,t⟩ := (lim (q.limit M n) _).mp m
  obtain ⟨f,k⟩ := q.2.2 _ l
  obtain ⟨_,s⟩ := M.slice g i
  exact M.small_stage n (s.run h p) k t

def IsHead (V : Relation U) (w z : U) := ∀x, Mem V x z ↔ Hered V w x

theorem KP.head (M : KP V) [Nonempty U] (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (q : FirstUncountable V a w) (e : RealLevel V a z) : IsHead V w z :=
  fun _ => ⟨M.level_hered n q e,M.hered_in_level l n q e⟩

theorem IsHead.trans (e : IsHead V w z) : Head.Trans V z :=
  fun _ m _ n => (e _).mpr (((e _).mp m).down n)

theorem IsHead.ord (e : IsHead V w z) (M : KP V) [Nonempty U] (n : Head.Omega V w)
    (q : FirstUncountable V a w) (x : U) :
    Mem V x a ↔ Mem V x z ∧ Head.Ord V x := by
  constructor
  · intro m
    have o := PairLex.member_ord q.1 m
    obtain ⟨f,h⟩ := q.2.2 _ m
    obtain ⟨t,p⟩ := M.successor x
    obtain ⟨g,r⟩ := h.more M n p
    exact ⟨(e _).mpr ⟨t,g,(KP.succ_ord o p).1,(p _).mpr (.inr rfl),r⟩,o⟩
  rintro ⟨m,o⟩
  obtain ⟨_,b⟩ := ((e _).mp m).counted
  exact q.below M o b

#print axioms KP.head
#print axioms IsHead.ord
end
end GapStudy.Separation
