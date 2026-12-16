import ZThree.Programs

/-! The good-state parameter is an actual subset of omega in the
working scope. Its definition uses the internal power set of omega.
The universal step and backwards closure rules follow directly from
the live-set formulation. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space History
open OneY.PairPTO.ACA Denumerable
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {x y a b G : Obj D} {R : Obj D → Obj D → Prop} {κ : Obj D} {r : ℕ}

theorem program_index (n : Numerical W) (k : ℕ) :
    ∃ R : Obj D → Obj D → Prop, LocalRelation W R ∧
      ∀ i j, R (natObj D i) (natObj D j) ↔ M.pred k i j := by
  simpa only [indexOf,encode_ofNat] using
    ProgramRead.relation n (ofNat Nat.Partrec.Code k)

def LiveSet (R : Obj D → Obj D → Prop) (a : Obj D) :=
  ∀ x, mem x a → ∃ y, mem y a ∧ R x y

def Bad (W : Scope D) (R : Obj D → Obj D → Prop) (x : Obj D) :=
  ∃ a, W.has a ∧ Sub a (omegaObj D) ∧ mem x a ∧ LiveSet R a

structure GoodSet (W : Scope D) (R : Obj D → Obj D → Prop) (G : Obj D) : Prop where
  numerical : Numerical W
  test : LocalRelation W R
  actual : ∀ i j, R (natObj D i) (natObj D j) ↔ M.pred stepIndex i j
  set : W.has G
  read : ∀ x, mem x G ↔ Here x ∧ ¬Bad W R x

theorem good_set (u : Working W (r+1) κ) : ∃ R G, GoodSet W R G := by
  obtain ⟨R,d,e⟩ := program_index u.numbers stepIndex
  obtain ⟨b,h,k⟩ := u.reals
  have q : Predicate W (fun x => Bad W R x) := by
    intro X τ x t
    have p : Fast W τ (fun z => ∃ a, mem a b ∧ mem (x z) a ∧ LiveSet R a) := by
      refine exMember (Mark.const h) ?_
      intro Y υ π m a l
      refine ((m.mark t).mem l).and (allMember l ?_)
      intro Z ξ ρ n y w
      refine exMember (n.mark l) ?_
      intro T θ σ v z i
      exact d.link (v.mark w) i
    exact p.congr fun _ => exists_congr fun _ => by rw [k];tauto
  obtain ⟨G,v,l⟩ := (q (Mark.id W)).neg.sep u.numbers.omega
  exact ⟨R,G,u.numbers,d,e,v,l⟩

namespace GoodSet
variable (g : GoodSet W R G)
include g

theorem numbers (m : mem x G) : Here x := ((g.read _).mp m).1

theorem survives (m : mem x G) (n : Here y) (e : R x y) : mem y G := by
  refine (g.read _).mpr ⟨n,?_⟩
  rintro ⟨a,h,k,p,d⟩
  have t := g.numbers m
  apply ((g.read _).mp m).2
  refine ⟨adj a x,Scope.adj h (Scope.down g.numerical.omega t),?_,
    (mem_adj _ _ _).mpr (.inr rfl),?_⟩
  · intro z l
    exact ((mem_adj _ _ _).mp l).elim (k z) fun q => q.symm ▸ t
  intro z l
  rcases (mem_adj _ _ _).mp l with s|rfl
  · obtain ⟨v,u,r⟩ := d z s
    exact ⟨_,(mem_adj _ _ _).mpr (.inl u),r⟩
  exact ⟨_,(mem_adj _ _ _).mpr (.inl p),e⟩

theorem intro (m : Here x) (p : ∀ y, Here y → R x y → mem y G) : mem x G := by
  refine (g.read _).mpr ⟨m,?_⟩
  rintro ⟨a,h,k,u,l⟩
  obtain ⟨y,v,w⟩ := l _ u
  exact ((g.read _).mp (p y (k _ v) w)).2 ⟨a,h,k,v,l⟩

theorem progresses (i : M.N) :
    mem (natObj D i) G ↔ ∀ j, M.pred stepIndex i j → mem (natObj D j) G := by
  constructor
  · exact fun m _ e => g.survives m (nat_mem _ _) ((g.actual _ _).mpr e)
  intro k
  refine g.intro (nat_mem _ _) ?_
  intro y h p
  obtain ⟨j,rfl⟩ := (Obj.numbers _).mp h
  exact k j ((g.actual _ _).mp p)

theorem well : Well W G (flip R) := by
  rintro b v ⟨x,m,h⟩
  obtain ⟨a,w,t⟩ := ((Mark.id W).mem (Mark.const v)).sep g.set
  by_contra! z
  refine ((g.read _).mp m).2 ⟨a,w,fun _ k => g.numbers ((t _).mp k).1,
    (t _).mpr ⟨m,h⟩,?_⟩
  intro k p
  obtain ⟨u,e⟩ := (t _).mp p
  obtain ⟨y,q,h,w⟩ := z _ u e
  exact ⟨_,(t _).mpr ⟨q,w⟩,h⟩

theorem certified {X : IBLP.Diagram} (m : mem (natObj D (Initial D X)) G) : Certified W X :=
  ⟨G,g.set,m,flip R,(fun _ _ _ _ x y => g.test y x),g.well,
    fun _ _ h t => ⟨((g.progresses _).mp h) _ t,(g.actual _ _).mpr t⟩⟩

end GoodSet
#print axioms good_set
#print axioms GoodSet.progresses
#print axioms GoodSet.certified
end GapStudy.ThreeSort.Local.Obj
