import ZThree.Chain

/-! The supremum of a chain indexed by the first uncountable
ordinal has enough room for every countable list of earlier
objects. We bound all least indices by a single smaller ordinal.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S : Space D} {a b c g h i u z : Obj D} {r : ℕ} {f : Obj D → Obj D}

structure Cofinal (K S : Space D) (f : Obj D → Obj D) : Prop where
  below : ∀ i, mem i (ordinal K) → mem (f i) (ordinal S)
  hits : ∀ y, Inside S y → ∃ i, mem i (ordinal K) ∧ before y (f i)

theorem Chain.top (w : Working W (r+1) (ordinal K))
    (q : Chain W K (ordinal K) b f) :
    ∃ S, W.has (ordinal S) ∧ Limit S ∧ mem b (ordinal S) ∧ Cofinal K S f := by
  obtain ⟨a,v,h⟩ := q.graph.range w.first.1
  have o : Ordinal (union a) := by
    apply union_ordinal
    intro x m
    obtain ⟨i,l,rfl⟩ := (h x).mp m
    exact q.ord _ l
  obtain ⟨S,t⟩ := all_ordinals o
  have low (i) (m : mem i (ordinal K)) : mem (f i) (ordinal S) := by
    have s := w.succ_lt m
    rw [t]
    exact (mem_union _ _).mpr ⟨_,(h _).mpr ⟨_,s,rfl⟩,(q.step _ _ m s (self_adj _)).1⟩
  have cover (x) (m : mem x (ordinal S)) :
      ∃ i, mem i (ordinal K) ∧ mem x (f i) := by
    rw [t] at m
    obtain ⟨y,k,l⟩ := (mem_union _ _).mp m
    obtain ⟨i,p,rfl⟩ := (h _).mp k
    exact ⟨i,p,l⟩
  have d := (ordinal_ord S).1 _ (low _ w.omega_lt) _ (q.base _ w.omega_lt).1
  refine ⟨S,t.symm ▸ Scope.union v,space_limit ⟨_,d⟩ ?_,d,low,?_⟩
  · intro x m
    obtain ⟨i,k,l⟩ := cover x m
    exact ⟨_,low _ k,l⟩
  intro y m
  obtain ⟨i,k⟩ := birth_ordinal y
  obtain ⟨j,g,l⟩ := cover i ((k.member (ordinal_ord S)).mp ((before_ordinal _ _).mpr m))
  exact ⟨j,g,(k.member (q.ord _ g)).mpr l⟩

def Margin (K : Space D) (g h x i : Obj D) :=
  mem i (ordinal K) ∧ ∃ y, before y g ∧ At g x y ∧
    ∃ z, before z h ∧ At h i z ∧ before y z

theorem margin_test (k : W.has (ordinal K)) (v : W.has g) (t : W.has h) :
    Link W (Margin K g h) := by
  intro X τ x i p q
  refine (q.mem (Mark.const k)).and (exEarlier (Mark.const v) ?_)
  intro Y υ π m y r
  refine ((Mark.const v).entry (m.mark p) r).and (exEarlier (Mark.const t) ?_)
  intro Z κ ρ n z l
  exact ((Mark.const t).entry ((m.trans n).mark q) l).and ((n.mark r).before l)

theorem Chain.margin (w : Working W (r+1) (ordinal K))
    (q : Chain W K (ordinal K) b f) (p : Cofinal K S f)
    (u : W.has g) (v : MapOn (omegaObj D) (level S) g) :
    ∃ i, mem i (ordinal K) ∧ ∀ n y, At g n y → before y (f i) := by
  obtain ⟨h,l,e⟩ := q.graph
  have d : Link W (Margin K g h) := margin_test w.first.1 u l
  obtain ⟨i,m,t⟩ := w.bound_relation w.numbers.omega
    (Covers.refl w.numbers.omega) (Link.select d)
    (fun _ _ _ _ _ _ a b => First.unique a b)
  refine ⟨i,m,?_⟩
  intro n y r
  obtain ⟨a,j⟩ := v.1.read r
  obtain ⟨k,b,c⟩ := p.hits y ((mem_level _ _).mp j)
  have f' := (e _ _).mpr ⟨b,rfl⟩
  obtain ⟨z,o⟩ := Link.first d (x:=n)
    ⟨k,b,y,r.bounds.2,r,_,f'.bounds.2,f',c⟩
  obtain ⟨z',y',_,p',u,_,l',b'⟩ := o.1
  obtain rfl := v.unique r p'
  obtain rfl := ((e _ _).mp l').2
  exact trans b' (earlier (q.step _ _ z' m (t _ a _ z' o)).1)

#print axioms Chain.margin
#print axioms Chain.top
end GapStudy.ThreeSort.Local.Obj
