import KPLevels.Cofinality

/-! Return to L in the two possible uncountability cases. If
the inner first uncountable is countable outside, there is already
a larger cardinal bound for the deletion argument inside. In the
other case the ambient descent is bounded, and the small inner
restriction has a rank which excludes that descent. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
namespace Core
variable (H : Core V) [Nonempty U] {A D R B G : Obj V}
include H

theorem injection_up (p : Injection (inL V) B A G) :
    ∃ g, Injection V B.val A.val g := by
  let L := H.class_passage
  have v : Fits V B.val A.val G.val := by
    refine ⟨?_,?_,?_⟩
    · intro x m
      let X : Obj V := ⟨x,B.property.down H.kp m⟩
      obtain ⟨i,n,t⟩ := p.1 X m
      exact ⟨_,n,(L.entry G X i).mp t⟩
    · intro x m i n j k r s
      let X : Obj V := ⟨x,B.property.down H.kp m⟩
      let I : Obj V := ⟨i,A.property.down H.kp n⟩
      let J : Obj V := ⟨j,A.property.down H.kp k⟩
      exact congrArg (fun z : Obj V => z.val)
        (p.2.1 (x:=X) m ((L.entry G X I).mpr r) ((L.entry G X J).mpr s))
    intro i k x m y n r s
    let X : Obj V := ⟨x,B.property.down H.kp m⟩
    let Y : Obj V := ⟨y,B.property.down H.kp n⟩
    let I : Obj V := ⟨i,A.property.down H.kp k⟩
    exact congrArg (fun z : Obj V => z.val)
      (p.2.2 X Y I ((L.entry G X I).mpr r) ((L.entry G Y I).mpr s))
  exact v.clean H.kp

theorem rank_smaller (u : FirstUncountable V b H.omega)
    (q : FirstUncountable (inL V) A H.natural) (i : Mem V A.val b) :
    Ranking (inL V) A H.natural := by
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  let B : Obj V := ⟨b,H.kp.inL_ord u.1⟩
  have big : Larger (inL V) B A := by
    rintro ⟨g,j⟩
    obtain ⟨_,k⟩ := H.injection_up j
    obtain ⟨_,l⟩ := u.2.2 _ i
    exact u.2.1 (k.comp l H.kp)
  exact H.class_kp.rank_below H.class_vl H.same_numbers q.1
    ((H.same_ord B).mpr u.1) big

theorem return_bounded (q : FirstUncountable (inL V) A H.natural)
    (e : Linear (inL V) D R) (h : HasLeast (inL V) D R)
    (k : Fall V H.omega D.val R.val f) (m : Mem V x A.val)
    (t : ∀i y, Graph.Entry V f i y → Mem V y x) : False := by
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  let X : Obj V := ⟨x,A.property.down H.kp m⟩
  have p : Head.Ord (inL V) X := PairLex.member_ord q.1 m
  have larger : Larger (inL V) A X := by
    rintro ⟨_,j⟩
    obtain ⟨_,g⟩ := q.2.2 X m
    exact q.2.1 (j.comp g H.class_kp)
  obtain ⟨C,s⟩ := H.class_kp.separate D (Def.mem ident (.const X))
  have sub : Sub (inL V) C D := fun _ j => ((s _).mp j).1
  have l : Linear (inL V) C R :=
    ⟨fun _ j => e.irrefl _ (sub _ j),
      fun _ _ _ i j l => e.trans _ _ _ (sub _ i) (sub _ j) (sub _ l),
      fun _ _ i j => e.total _ _ (sub _ i) (sub _ j)⟩
  have min : HasLeast (inL V) C R := by
    rintro U ⟨z,z0,v⟩
    obtain ⟨S,b0⟩ := H.class_kp.separate C (Def.mem ident (.const U))
    obtain ⟨y,_,w,o⟩ := h _ ⟨z,sub _ z0,(b0 _).mpr ⟨z0,v⟩⟩
    obtain ⟨y0,j⟩ := (b0 _).mp w
    exact ⟨y,y0,j,fun _ r v => o _ (sub _ r) ((b0 _).mpr ⟨r,v⟩)⟩
  obtain ⟨_,_,r⟩ := l.exhaust H.class_kp min (fun _ j => ((s _).mp j).2) p q.1 larger
  have fall : Fall V H.omega C.val R.val f := by
    refine ⟨k.1,?_,k.2.2⟩
    intro i y v
    have j := k.2.1 _ _ v
    exact (s ⟨y,D.property.down H.kp j⟩).mpr ⟨j,t _ _ v⟩
  exact H.kp.exclusive H.least (H.rank_up r) fall

theorem rank_same (sep : Delta2 V H.omega) (u : FirstUncountable V A.val H.omega)
    (q : FirstUncountable (inL V) A H.natural) : Ranking (inL V) A H.natural := by
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  intro D R sub e
  rcases H.class_kp.least_or_fall H.class_vl H.same_numbers D R with min|p
  · right
    by_contra h
    obtain ⟨f,k⟩ := H.external_path sep q sub e h
    obtain ⟨_,_,l⟩ := H.family_up q
    have t (i x) (v : Graph.Entry V f i x) : Mem V x A.val :=
      sub ⟨x,D.property.down H.kp (k.2.1 _ _ v)⟩ (k.2.1 _ _ v)
    obtain ⟨x,m,t⟩ := l.bounds H.kp H.least u k.1 t
    exact H.return_bounded q e min k m t
  exact .inl p

theorem inner_ranking (sep : Delta2 V H.omega) (u : FirstUncountable V b H.omega)
    (q : FirstUncountable (inL V) A H.natural) : Ranking (inL V) A H.natural := by
  have k := (H.first_abs _).mp q
  rcases H.kp.compare k.1 u.1 with m|rfl|m
  · exact H.rank_smaller u q m
  · exact H.rank_same sep u q
  have h : Small V b H.omega := (k.2.2 _ m).imp id fun ⟨g,_,x⟩ => ⟨g,x⟩
  exact (u.2.1 ((H.kp.small_iff H.ord _).mp h)).elim

#print axioms rank_smaller
#print axioms rank_same
#print axioms inner_ranking
end Core
end
end GapStudy.Separation
