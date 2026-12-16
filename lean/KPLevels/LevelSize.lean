import KPLevels.Letters

/-! Constructible levels at the first uncountable ordinal fit
inside that ordinal. The cardinal comparison itself only uses a
pair packing for the height and the real history ending there. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

namespace Letters
variable {R : Resource V c g} (L : Letters R a d) [Nonempty U]
include L

theorem tuples (p : Val.Domain V b v) (q : Sub V b d) : Sub V v d := by
  obtain ⟨w,e⟩ := R.H.kp.separate v (Def.mem ident (.const d))
  have localD : Val.Local V b w := by
    refine ⟨fun _ m => (p.1 _).mp ((e _).mp m).1,?_,?_⟩
    · obtain ⟨z,k,r⟩ := p.2.1
      exact ⟨_,(e z).mpr ⟨k,L.zero r⟩,r⟩
    intro f m x n
    obtain ⟨v0,d0⟩ := (e f).mp m
    obtain ⟨y,y0,h⟩ := p.2.2 _ v0 _ n
    obtain ⟨l,r,s,⟨u,t,j⟩,z⟩ := h
    have a0 := L.pair (L.num _ (r _ R.H.least.1)) (q _ n) j
    have b0 : Adjoins V f u y := by
      intro p
      exact (z _).trans (or_congr Iff.rfl
        ⟨fun h => R.H.same_pair h j,by rintro rfl;exact j⟩)
    exact ⟨_,(e y).mpr ⟨y0,L.join d0 a0 b0⟩,l,r,s,⟨u,t,j⟩,z⟩
  have full := (Valuation.complete R.H).mpr localD
  exact fun _ m => ((e _).mp ((full.1 _).mpr ((p.1 _).mp m))).2

theorem decode (r : Levels.History.Runs V a g z)
    (j : Levels.Row V g i b v t) (i0 : Mem V i a)
    (p0 : Levels.Legal V (Truth.tests V) b v f p)
    (q : Levels.Defines V (Truth.tests V) b v t f p x)
    (x0 : Mem V x c) (e : Sub V b d) : Mem V x d := by
  have l : Truth.RowTest V b v t := (r.2.2.2.1 _ _ _ _ j).2.2.1
  obtain ⟨m,w⟩ := R.H.kp.successor i
  obtain ⟨n,y⟩ := R.H.kp.successor m
  have m0 := L.join (L.ord _ i0) (L.ord _ i0) w
  have n0 := L.join m0 m0 y
  obtain ⟨up,_,_,_,_,k⟩ := p0
  have p' := L.tuples l.1 e _ up
  exact L.call n0 (L.formula k) p' x0 (.inr ⟨m,(y _).mpr (.inr rfl),y,.inr
    ⟨i,(w _).mpr (.inr rfl),w,R.decode j (L.sub _ p') x0 q⟩⟩)

theorem contains (r : Levels.History.Runs V a g z) : Sub V z d := by
  have h : ∀ i, AtIndex V g d i := by
    refine R.H.kp.induction (fo_at_index _ _) ?_
    intro i ih f v t j x l
    obtain ⟨u,_,_,vac,lim,nxt⟩ := r.2.2.2.1 _ _ _ _ j
    by_cases q : Levels.Vacant V i
    · exact (vac q _ l).elim
    by_cases p : ∃k, Levels.Before V k i
    · obtain ⟨k,m⟩ := p
      have k0 := u.down r.1 m.1
      obtain ⟨b,w,s,e⟩ := r.2.2.1 _ (.inl k0)
      obtain ⟨y,z,u,g⟩ := (nxt k m _ _ _ e).1 x l
      have b0 : Sub V b d := fun y y0 => (ih k m.1 _ _ _ e y y0).1
      have xc := R.safe.1 _ (row_coords R.safe.1 R.graph j).2.1 _ l
      exact ⟨L.decode r e k0 u g xc b0,fun y m => b0 _ ((g y).mp m).1⟩
    obtain ⟨k,m,b,w,s,e,v⟩ := (lim ⟨q,p⟩ x).mp l
    exact ih k m _ _ _ e x v
  obtain ⟨v,t,j⟩ := r.2.2.2.2
  exact fun x m => (h a _ _ _ j x m).1

end Letters

namespace KP
variable (M : KP V) [Nonempty U]
include M

theorem level_injection (l : Head.Omega V w) (u : Sub V w a)
    (T : Packing V a) (r : RealLevel V a z) : ∃f, Injection V z a f := by
  obtain ⟨g,h⟩ := r
  let H : Core V := ⟨M,w,l⟩
  obtain ⟨c,p,n,m,q,_⟩ := H.ready a g z
  let R : Resource V c g := ⟨H,p,n,q,a,z,h⟩
  obtain ⟨f0,v⟩ := R.tree T
  obtain ⟨d,e⟩ := M.range_of a c f0
  have k := v.letters u (p.1 _ m) e
  obtain ⟨Y⟩ := v.label e (k.contains h)
  exact Y.pin M h.1

theorem level_size (l : Head.Omega V w) (q : FirstUncountable V a w)
    (r : RealLevel V a z) : ∃f, Injection V z a f := by
  obtain ⟨T⟩ := M.packing l q
  exact M.level_injection l (q.1.1 _ (q.omega M l)) T r

theorem w1_level (u : Constructible Truth.checks V) (l : Head.Omega V w)
    (q : FirstUncountable V a w) : ∃z f, RealLevel V a z ∧ Injection V z a f := by
  obtain ⟨z,e⟩ := M.realLevel_exists u q.1
  obtain ⟨f,h⟩ := M.level_size l q e
  exact ⟨z,f,e,h⟩

#print axioms level_injection
#print axioms level_size
#print axioms w1_level
end KP
end
end GapStudy.Separation
