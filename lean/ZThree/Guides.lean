import ZThree.SparseTransport

/-! A row guide is an actual set graph below its target, with a
single slot of simultaneous reflection. It transports whole partial
maps whose source is below the fixed cut. Horizontal guides need
not have countable source. -/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T A B L : Space D} {P G a b c g h x y u w z i : Obj D}
    {v : Generic W K P} {φ ψ : Query} {j : Obj D → Obj D}

def Reflects (v : Generic W K P) (G : Obj D) (φ ψ : Query) (a b g i : Obj D) :=
  ∀ x y, At g x y → (∃ d, v.verifies G φ ψ b i y d) →
    ∃ d, v.verifies G φ ψ a i x d

def Transports (z a g : Obj D) :=
  ∀ x h, before x z → before h a → Segment x h → At g h (chain h g)

def Fixes (z g : Obj D) := ∀ x, before x z → At g x x

structure Guide (v : Generic W K P) (G : Obj D) (φ ψ : Query)
    (z a b g i : Obj D) : Prop extends Total a g where
  left : v.position a
  right : v.position b
  gap : before a b
  graph : before g b
  fixes : Fixes z g
  transports : Transports z a g
  sparse : Sparse z a g
  reflects : Reflects v G φ ψ a b g i

omit [OrderedBasis D] in
theorem strict_id (S : Space D) : StrictMap S id :=
  ⟨fun _ _ _ _ e => e,fun _ _ o => o⟩

theorem keeps_id (L S : Space D) : KeepsMaps L S id :=
  fun _ _ _ _ d => Pushed.identity d.bare

theorem as_relation (e : GraphOf (level S) j g) :
    At g x y ↔ before x (ordinal S) ∧ j x=y :=
  e.read.trans (and_congr (level_order _ _) Iff.rfl)

theorem recovers (e : GraphOf (level S) j g) (k : KeepsMaps L S j) :
    Transports (ordinal L) (ordinal S) g := by
  intro x h l t d
  have s := (before_ordinal _ _).mp t
  have y := k ((before_ordinal _ _).mp l) s d
  have q : Pushed j h (chain h g) :=
    Pushed.chain e fun _ _ u => (level_order _ _).mpr (trans u.bounds.2 t)
  exact (as_relation e).mpr ⟨t,y.unique q⟩

theorem of_function (s : StrictMap S j) (k : KeepsMaps L S j) (sp : KeepsSparse L S j) (lft : L ≤ S)
    (f : ∀ x, Inside L x → j x=x) (e : Inside T g) (q : GraphOf (level S) j g)
    (a : v.position (ordinal S)) (b : v.position (ordinal T)) (l : S < T)
    (r : v.mirror G φ ψ S T j i) :
    Guide v G φ ψ (ordinal L) (ordinal S) (ordinal T) g i := by
  refine ⟨s.total q,a,b,earlier (ordinal_lt.mpr l),(before_ordinal _ _).mpr e,?_,
    recovers q k,sparse_carries q sp,?_⟩
  · intro x h
    exact (as_relation q).mpr ⟨(before_ordinal _ _).mpr (by
      exact ((before_ordinal _ _).mp h).up lft),f _ ((before_ordinal _ _).mp h)⟩
  intro x y h
  obtain ⟨m,rfl⟩ := q.read.mp h
  exact r x ((mem_level _ _).mp m)

theorem shrink_guide (h : Guide v G φ ψ z a b g i) (m : before c z) :
    Guide v G φ ψ c a b g i :=
  {h with fixes := fun _ p => h.fixes _ (trans p m)
          transports := fun _ _ p => h.transports _ _ (trans p m)
          sparse := fun _ u _ p => h.sparse _ u _ (trans p m)}

#print axioms recovers
#print axioms of_function
end GapStudy.ThreeSort.Local.Obj.Branch
