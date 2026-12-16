import ZThree.SegmentTransport

/-! Low reflection requirements for every ground countable set
of parameters can be met simultaneously, including all internal
slots. -/
namespace GapStudy.ThreeSort.Local.Obj.Generic
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T A L : Space D} {P G a p x y b i : Obj D} {φ ψ : Query}
    {ps : List Query} {v : Generic W K P} {j : Obj D → Obj D}

def position (v : Generic W K P) (b : Obj D) := v.TrueAt (Position W K b)
def verifies (v : Generic W K P) (G : Obj D) (φ ψ : Query) (b i x y : Obj D) :=
  v.TrueAt (Accept W K P G φ ψ b i x y)

def mirror (v : Generic W K P) (G : Obj D) (φ ψ : Query) (S T : Space D)
    (j : Obj D → Obj D) (i : Obj D) :=
  ∀ x, Inside S x → (∃ y, v.verifies G φ ψ (ordinal T) i (j x) y) →
    ∃ y, v.verifies G φ ψ (ordinal S) i x y

def Enough (v : Generic W K P) (G : Obj D) (φ : Query) (ps : List Query) :=
  ∀ A, W.has (ordinal A) → High W K (ordinal A) → ∀ a, W.has a →
    Countable W a → Sub a (level A) →
    ∃ U : Span W K A P G φ, Sub a U.t ∧ v.has U.r ∧ U.Checked ps

theorem enough [_root_.Countable M.F] [_root_.Countable M.R]
    (H : Gauge W K P G) (m : mem p P) (φ : Query) (ps : List Query) :
    ∃ v : Generic W K P, v.has p ∧ v.Enough G φ ps := by
  let R := fun t : Space D × Obj D => W.has (ordinal t.1) ∧ High W K (ordinal t.1) ∧
    W.has t.2 ∧ Countable W t.2 ∧ Sub t.2 (level t.1)
  let F := fun (t : {x // R x}) q =>
    ∃ U : Span W K t.val.1 P G φ, Sub t.val.2 U.t ∧ q=U.r ∧ U.Checked ps
  have d (t) : Everywhere P (F t) := by
    intro q k
    obtain ⟨a,b,c,f,g⟩ := t.property
    obtain ⟨U,e,l,h⟩ := Span.suitable H a b φ c g f k ps
    exact ⟨_,l,U,e,rfl,h⟩
  obtain ⟨v,h,t⟩ := generic_with H.force m F d
  refine ⟨v,h,?_⟩
  intro A a b x c f g
  obtain ⟨q,s,U,l,rfl,u⟩ := t ⟨(A,x),a,b,c,f,g⟩
  exact ⟨U,l,s,u⟩

theorem mirror_from (H : Gauge W K P G) (u : W.has (ordinal T))
    (t : Here i) (r : v.has p) (h : ReflectAt W K P G φ ψ S T j i p) :
    v.mirror G φ ψ S T j i := by
  rintro x w ⟨y,q,l,m⟩
  obtain ⟨z,k,a,b⟩ := v.extend r l
  obtain ⟨y',e⟩ := h z a _ w ⟨y,(accept_regular H u t _ _ _ _).keep _ (v.legal l) m _ b⟩
  exact ⟨y',z,k,e⟩

theorem pos_fixed (v : Generic W K P) (e : FixedPos W K x) : v.position x :=
  v.nonempty.imp fun _ h => ⟨h,.inl e⟩

theorem position.allowed (t : v.position x) : Admits x := by
  obtain ⟨_,_,r⟩ := t
  exact r.elim (FixedPos.allowed v.force.data.toWorking) fun u => u.2.1

theorem position.ord (t : v.position x) : Ordinal x := t.allowed.1.1

theorem position.stage (t : v.position x) :
    ∃ S, ordinal S=x ∧ Limit S ∧ counts D < S := by
  obtain ⟨S,rfl⟩ := all_ordinals t.ord
  exact ⟨S,rfl,(limit_iff _).mp t.allowed.1,ordinal_lt.mp t.allowed.2⟩

theorem Enough.cofinal (e : v.Enough G φ ps) (H : Gauge W K P G) (w : W.has a)
    (c : Countable W a) (m : Sub a (level K)) :
    ∃ L, counts D < L ∧ L < K ∧ Sub a (level L) ∧ v.position (ordinal L) ∧
      ∀ ψ ∈ ps, ∀ i, Here i → v.mirror G φ ψ L K id i := by
  obtain ⟨A,u,h,l⟩ := high_cover H.force.data H.force.data.first.1
  have b : Sub a (level A) := fun _ r => (mem_level _ _).mpr
    (((mem_level _ _).mp (m _ r)).up (inside_ordinal.mp l).1)
  obtain ⟨U,t,f,g⟩ := e _ u h a w c b
  have z := U.matchUp.transfer U.inv (inside_ordinal.mpr U.matchUp.ltB)
  rw [U.matchUp.toAlignedHull.critical U.inv] at z
  exact ⟨U.L,U.matchUp.highL,Height.Lt.trans U.matchUp.ltB U.matchUp.smallB,
    U.low_parameters m t,⟨_,f,z.mp (.inl (.inl rfl))⟩,fun _ j _ k =>
    mirror_from H H.force.data.first.1 k f (U.reflect_critical g j k)⟩

#print axioms enough
#print axioms Enough.cofinal
end GapStudy.ThreeSort.Local.Obj.Generic
