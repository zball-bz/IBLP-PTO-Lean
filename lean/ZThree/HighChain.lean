import ZThree.Higher

/-! First high positions and iterations of this operation along
an arbitrary internal ordinal. A witness to minimality needs only
the bounded predecessor search; no truth predicate is involved.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P : Obj D → Prop} {a b g h i x y : Obj D}
    {r j : ℕ} {c : Bool} {X : Type} {τ : Input D X}
    {u v w : X → Obj D}

theorem grade_first_in (s : Rules W j) (p : Grade W c j (OneArg D) P)
    (e : ∃ x, W.has x ∧ P x) : ∃ x, W.has x ∧ First P x := by
  obtain ⟨x,h,q⟩ := e
  obtain ⟨T,t,u⟩ := Scope.lower_stage h
  obtain ⟨b,v,l⟩ := s.sep p t
  obtain ⟨y,a,k⟩ := least b ⟨_,(l _).mpr ⟨(mem_level _ _).mpr u,q⟩⟩
  obtain ⟨m,w⟩ := (l _).mp a
  exact ⟨_,Scope.down v a,w,fun z r s => k _ r (l z |>.mpr
    ⟨(mem_level _ _).mpr (((mem_level _ _).mp m).before r),s⟩)⟩

theorem high_cover (p : Prepared W (r+1) K) (h : W.has x) :
    ∃ S, W.has (ordinal S) ∧ High W K (ordinal S) ∧ Inside S x := by
  obtain ⟨T,t,v⟩ := Scope.lower_stage h
  obtain ⟨S,u,l,m⟩ := higher p (Scope.ordinal_of_level t) (ordinal_ord T)
  exact ⟨S,u,l,v.up (ordinal_lt.mp m).1⟩

def Beyond (W : Scope D) (K : Space D) (b g i y : Obj D) :=
  High W K y ∧ before b y ∧ ∀ j, mem j i → ∀ z, before z g → At g j z → before z y

def Raise (W : Scope D) (K : Space D) (b g i y : Obj D) := First (Beyond W K b g i) y

theorem beyond_delta (p : Prepared W (r+1) K) (l : W.has b)
    (d : Mark W τ u) (a : Mark W τ v) (t : Mark W τ w) :
    Delta W 1 τ (fun z => Beyond W K b (u z) (v z) (w z)) := by
  have m : Plain W τ (fun z => ∀ j, mem j (v z) → ∀ y, before y (u z) →
      At (u z) j y → before y (w z)) := by
    refine Plain.forallPart false a ?_
    intro Y υ π n j k
    refine Plain.forallPart true (n.pull d) ?_
    intro Z ξ ρ o y h
    let e := n.trans o
    exact (Plain.entry (e.pull d) (o.pull k) h).imp (Plain.before h (e.pull t))
  exact (high_delta p t).and (p.schemas.rules _ (by omega))
    (((Plain.before (Mark.const l) t).and m).delta _)

theorem raise_delta (p : Prepared W (r+1) K) (l : W.has b)
    (d : Mark W τ u) (a : Mark W τ v) (t : Mark W τ w) :
    Delta W 1 τ (fun z => Raise W K b (u z) (v z) (w z)) := by
  let s := p.schemas.rules 1 (by omega)
  intro c
  refine s.both (beyond_delta p l d a t c) (s.forallPart true t ?_)
  intro Y υ π n y k
  exact (beyond_delta p l (n.pull d) (n.pull a) k).neg c

theorem beyond_local (W : Scope D) (K : Space D) (o : Ordinal a) (d : mem i a)
    (l : Align a mem i g h) (b y : Obj D) :
    Beyond W K b g i y ↔ Beyond W K b h i y := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro p j k u _ t
    have v := (l _ (o.1 _ d _ k) k _).mpr t
    exact p _ k _ v.bounds.2 v
  intro p j k u _ t
  have v := (l _ (o.1 _ d _ k) k _).mp t
  exact p _ k _ v.bounds.2 v

theorem high_equations (p : Prepared W (r+1) K) (t : W.has a) (o : Ordinal a)
    (l : W.has b) : Equations W a mem (Raise W K b) := by
  refine ⟨t,fun _ _ _ _ x y => Plain.mem x y,well_mem t,
    fun _ _ _ _ _ g i y => raise_delta p l g i y false,?_,?_,?_⟩
  · intro g h i y _ _ m _ v
    have e : Beyond W K b g i=Beyond W K b h i :=
      funext fun _ => propext (beyond_local W K o m v _ _)
    unfold Raise
    rw [e]
  · exact fun _ _ _ _ _ _ _ _ g h => First.unique g h
  intro g i v _ h _
  obtain ⟨S,u,k,w⟩ := high_cover p (Scope.dbl l v)
  obtain ⟨a,bg⟩ := w.double ((dbl_eq _ _ _).mpr rfl)
  have e : ∃ y, W.has y ∧ Beyond W K b g i y :=
    ⟨_,u,k,(before_ordinal _ _).mpr a,
      fun _ _ _ q _ => (before_ordinal _ _).mpr (bg.before q)⟩
  exact grade_first_in (p.schemas.rules 1 (by omega))
    (beyond_delta p l (Mark.const v) (Mark.const (Scope.down t h)) (Mark.id W) false) e

theorem high_chain (p : Prepared W (r+1) K) (t : W.has a) (o : Ordinal a) (l : W.has b) :
    ∃ g, W.has g ∧ Complete a mem (Raise W K b) g := (high_equations p t o l).solve p.schemas

#print axioms raise_delta
#print axioms high_chain
end GapStudy.ThreeSort.Local.Obj
