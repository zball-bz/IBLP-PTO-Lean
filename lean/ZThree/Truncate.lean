import ZThree.Inherit

/-!
Choose an initial cardinal cutoff if any stage exceeds the common
index set. Since its smaller enumeration graphs lie below the
cutoff, the previously proved two-window collection argument
applies without a new reflection assumption.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {μ x : Obj D} {r : ℕ} {S T K : Space D}

theorem padding (s : Schemas W (r+1)) (n : Numerical W) (p : W.has (ordinal S)) :
    ∃ U V : Space D, ∃ _ : Limit U, ∃ v : Limit V,
      S < U ∧ U < V ∧ Within (.atLimit V v) W := by
  obtain ⟨U,k,l,h⟩ := limit_upper s n p (ordinal_ord S)
  cases W with
  | all =>
    obtain ⟨V,m,v⟩ := larger_limit U
    exact ⟨U,V,l,v,ordinal_lt.mp h,m,.full _⟩
  | atLimit T v =>
    exact ⟨U,T,l,v,ordinal_lt.mp h,inside_ordinal.mp k,.refl _⟩

theorem Cardinal.branch (k : Cardinal W μ (ordinal S)) (s : Schemas W (r+1))
    (n : Numerical W) (p : Reservoir W μ) (m : Pool μ) (u : Inside S μ) :
    Branch μ (.atLimit S (k.limit s p)) := by
  obtain ⟨U,V,l,v,h,g,b⟩ := padding s n k.1
  have q : CutOff μ S U V := by
    refine ⟨l,v,h,g,u.up h.1,?_,?_⟩
    · intro T t
      have y := (k.inherit_cover s n p (k.limit s p) u (level_lower t)).mpr (k.stage s p t)
      exact y.up (Within.limits h.1)
    intro d
    apply k.2.2.1
    exact (d.up b).sub fun _ e => (mem_level _ _).mpr ((mem_ordinal _ _).mp e).1
  exact Branch.cut q m

theorem Working.reservoir (w : Working W (r+1) (ordinal K)) :
    Reservoir W (level K) := by
  have a := ((mem_ordinal _ _).mp w.omega_lt).1
  exact (level_pool w.is_limit).reservoir (Scope.lower_level w.first.1)
    (fun _ h => (mem_level _ _).mpr (a.down h))

theorem Working.small_for (w : Working W (r+1) (ordinal K))
    (k : Cardinal W (level K) (ordinal S)) : K < S := by
  have u := Scope.lower_level w.first.1
  exact k.small ((Covers.refl u).sub fun _ m => (mem_level _ _).mpr ((mem_ordinal _ _).mp m).1)

structure Prepared (W : Scope D) (r : ℕ) (K : Space D) :
    Prop extends Working W r (Obj.ordinal K) where
  cover : ∀ x, W.has x → Covers W (level K) x

theorem Working.restrict (w : Working W (r+1) (ordinal K))
    (t : LevelCA M (r+1)) (k : Cardinal W (level K) (ordinal S)) :
    Prepared (.atLimit S (k.limit w.schemas w.reservoir)) (r+1) K := by
  have p := w.small_for k
  have u := level_lower p
  have b := k.branch w.schemas w.numbers w.reservoir (level_pool w.is_limit) u
  have l := k.limit w.schemas w.reservoir
  have h := k.inherit_first w w.reservoir l p
  have n := scope_numbers (.atLimit S l) ((inside_ordinal.mpr p).down w.omega_lt)
  refine ⟨⟨b.schemas t,n,h⟩,?_⟩
  intro x a
  obtain ⟨T,d,r⟩ := earlier_stage l a
  have g := k.stage w.schemas w.reservoir d
  have v := (k.inherit_cover w.schemas w.numbers w.reservoir l u (level_lower d)).mpr g
  exact v.sub fun _ e => (mem_level _ _).mpr (r.down e)

theorem Working.prepare (w : Working W (r+1) (ordinal K)) (t : LevelCA M (r+1)) :
    ∃ V : Scope D, Prepared V (r+1) K := by
  by_cases p : ∀ x, W.has x → Covers W (level K) x
  · exact ⟨W,w,p⟩
  push Not at p
  obtain ⟨a,u,d⟩ := p
  obtain ⟨A,k,h⟩ := Scope.lower_stage u
  have m : ¬Covers W (level K) (ordinal A) := by
    intro f
    have g := named_cover w.schemas w.reservoir.distinct w.reservoir.coding
      (Scope.ordinal_of_level k) f
    exact d (g.sub fun _ l => (mem_level _ _).mpr (h.down l))
  obtain ⟨x,q⟩ := minimize w.schemas w.reservoir.coding.1
    (Scope.ordinal_of_level k) (ordinal_ord A) m
  obtain ⟨S,rfl⟩ := all_ordinals q.2.1
  exact ⟨_,w.restrict t q⟩

#print axioms Working.prepare
end GapStudy.ThreeSort.Local.Obj
