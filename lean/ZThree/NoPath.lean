import ZThree.OrderType

/-!
A represented rank forbids *ambient* descending paths, even when
their real codes are absent from the interpreted scope. The minimum
is taken using a uniform low predicate with the path as a parameter.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {f : Obj D → Obj D} {a g : Obj D} {r : ℕ}

def GraphIn (D : Basis M) (F : M.N → M.N) (u : M.R) :=
  ∀ i x, M.lower (D.B.pack i x) u ↔ F i=x

theorem path_value {F : M.N → M.N} {u : M.R} (e : GraphIn D F u) (g : Obj D) :
    Unary false 0 (fun y => ∃ i, At g (natObj D (F i)) y) := by
  have d : Binary false 0 (At g) :=
    ((constant g).entry (Mark.left _) (Mark.right _)).small.cost
  obtain ⟨A,k⟩ := d
  obtain ⟨U,h,t⟩ := Space.common A (counts D)
  refine ⟨U,?_⟩
  intro X Γ S ι s v a
  have y : Address Γ S ι := a id rfl
  refine zero.mpr (exN ?_)
  intro Y Δ π m i p
  have q : Num Δ (fun w => F (i w)) := by
    constructor
    intro Z Θ ρ n j b
    exact (D.B.bits (Term.const u) (n.num p) b).congr fun _ => e _ _
  have w := NatRead ((Forward.fixed t).trans (v.comp m)) q
  exact zero.mp (k (s.comp m) ((Forward.fixed h).trans (v.comp m)) (seen_two w (y.comp m)))

theorem SetMap.blocks (p : SetMap W a f) {F : M.N → M.N} {u : M.R}
    (e : GraphIn D F u) (l : ∀ i, mem (natObj D (F i)) a)
    (v : ∀ i, before (f (natObj D (F (D.B.succ i)))) (f (natObj D (F i)))) : False := by
  obtain ⟨g,_,q⟩ := p
  have k := path_value e g
  obtain ⟨y,⟨i,m⟩,h⟩ := k.first (zero_iff.mpr D.B.low)
    ⟨_,D.B.zero,(q _ _).mpr ⟨l _,rfl⟩⟩
  obtain rfl := ((q _ _).mp m).2
  exact h _ (v i) ⟨_,(q _ _).mpr ⟨l _,rfl⟩⟩

theorem Well.blocks {R : Obj D → Obj D → Prop} (p : Well W a R)
    (s : Schemas W (r+1)) (h : W.has a) (d : LocalRelation W R)
    {F : M.N → M.N} {u : M.R} (e : GraphIn D F u)
    (l : ∀ i, mem (natObj D (F i)) a)
    (v : ∀ i, R (natObj D (F (D.B.succ i))) (natObj D (F i))) : False := by
  obtain ⟨f,t,k⟩ := collapse s h d p
  exact t.blocks e l (fun i => earlier (k.image (l _) (l _) (v i)))

theorem path_closure {F : M.N → M.N} {u : M.R} (e : GraphIn D F u)
    (g : mem (natObj D (F D.B.zero)) a)
    (v : ∀ i, mem (natObj D (F i)) a → mem (natObj D (F (D.B.succ i))) a) :
    ∀ i, mem (natObj D (F i)) a := by
  obtain ⟨V,h,t⟩ := extend (counts D) a
  have q : Num (numCtx M) F := by
    constructor
    intro X Γ π m j p
    exact (D.B.bits (Term.const u) (m.num (numId M)) p).congr fun _ => e _ _
  have d := read_bits (Visible.const V) (.fixed h) (.fixed t) q
  refine (d.toDef false 0).strong D.B.ar.model (zero_iff.mpr D.B.low) ?_
  intro i ih
  rcases D.B.ar.pred i with rfl|⟨j,rfl⟩
  · exact g
  exact v _ (ih _ (D.B.ar.lt_succ j))

#print axioms Well.blocks
#print axioms path_closure
end GapStudy.ThreeSort.Local.Obj
