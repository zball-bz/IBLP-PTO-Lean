import Capacity.Sequence

/-! Simultaneous positive evidence, its dense closure, and the uniform
bound equivalent to the absence of witnesses. -/
namespace GapStudy.Refutation

abbrev Test {S : Site} (A : Fibre S) := ∀ ⦃w⦄, A.D w → Prop

namespace Scale
variable {C : Scale} {A : Fibre C.G}
  {x y : C.Seq} {P Q : Test A} {a : C.Stream A x}

def At (P : Test A) (a : C.Stream A x) : Prop := ∀ i, P (a i)

def Hit (P : Test A) (a : C.Stream A x) : Prop :=
  ∀ ⦃y⦄ (f : C.Arrow x y), ∃ z, ∃ g : C.Arrow y z, At P (C.along A (thenMap f g) a)

def Miss (P : Test A) (a : C.Stream A x) : Prop :=
  ∀ ⦃y⦄ (f : C.Arrow x y), ¬Hit P (C.along A f a)

def Absent (P : Test A) {w : C.G.W} (a : A.D w) (b : ℕ) : Prop :=
  ∀ ⦃v⦄ (f : C.G.Hom w v), b ≤ C.pay v → ¬P (A.map f a)

theorem Hit.keep (h : Hit P a) (f : C.Arrow x y) : Hit P (C.along A f a) := by
  intro z g
  obtain ⟨u,j,e⟩ := h (thenMap f g)
  exact ⟨u,j,by simpa only [along_comp] using e⟩

theorem Hit.now (h : Hit P a) : ∃ y, ∃ f : C.Arrow x y, At P (C.along A f a) := by
  obtain ⟨y,f,t⟩ := h (unit x)
  exact ⟨y,f,by simpa only [along_comp,along_unit] using t⟩

theorem Hit.reg (h : ∀ ⦃y⦄ (f : C.Arrow x y), ∃ z, ∃ g : C.Arrow y z,
    Hit P (C.along A (thenMap f g) a)) : Hit P a := by
  intro y f
  obtain ⟨z,g,e⟩ := h f
  obtain ⟨t,k,u⟩ := e.now
  exact ⟨t,thenMap g k,by simpa only [along_comp] using u⟩

theorem At.keep (h : At P a) (s : A.Stable (@P)) (f : C.Arrow x y) :
    At P (C.along A f a) := fun i => s (f.app i) (h (f.ix i))

theorem At.hit (h : At P a) (s : A.Stable (@P)) : Hit P a :=
  fun _ f => ⟨_,unit _,h.keep s (thenMap f _)⟩

theorem Hit.join (r : A.Stable (@P)) (h : Hit P a) (k : Hit Q a) :
    Hit (A:=A) (fun {_} t => P t ∧ Q t) a := by
  intro y f
  obtain ⟨z,g,e⟩ := h f
  obtain ⟨u,j,d⟩ := k (thenMap f g)
  have t := e.keep r j
  rw [along_comp] at t
  simp only [along_comp] at d
  refine ⟨u,thenMap g j,?_⟩
  simp only [along_comp]
  exact fun i => ⟨t i,d i⟩

theorem Miss.keep (h : Miss P a) (f : C.Arrow x y) : Miss P (C.along A f a) := by
  intro z g t
  exact h (thenMap f g) (by rwa [along_comp])

theorem miss_iff (s : A.Stable (@P)) :
    Miss P a ↔ ∃ b, ∀ i, b ≤ i → Absent (C:=C) P (a i) b := by
  constructor
  · intro h
    apply C.uniform (x:=x) (fun {i _} f => P (A.map f (a i)))
    intro y f t
    exact h f (At.hit t s)
  rintro ⟨b,h⟩ y f e
  obtain ⟨z,g,t⟩ := e.now
  rw [← along_comp] at t
  exact h _ ((thenMap f g).le b) ((thenMap f g).app b) (z.enough b) (t b)

theorem hit_of_not (h : ∀ ⦃y⦄ (f : C.Arrow x y), Miss P (C.along A f a) → False) :
    Hit P a := by
  apply Hit.reg
  intro y f
  by_contra b
  exact h f fun _ g e => b ⟨_,g,by rwa [along_comp]⟩

/-- A local allocation rule requiring a prescribed reserve only when the
challenge has a uniform bound. The resulting predicate is a negation. -/
theorem hit_iff_miss (s : A.Stable (@P)) (t : A.Stable (@Q))
    (no : ∀ ⦃w⦄ (z : A.D w), P z → Q z → False)
    (alloc : ∀ b, ∃ d, ∀ ⦃w⦄ (z : A.D w), d ≤ C.pay w → Absent (C:=C) Q z b →
      ∃ v, ∃ f : C.G.Hom w v, b ≤ C.pay v ∧ P (A.map f z)) :
    Hit P a ↔ Miss Q a := by
  constructor
  · intro h y f e
    obtain ⟨z,g,u⟩ := (h.keep f).now
    obtain ⟨v,k,m⟩ := (e.keep g).now
    exact no _ (u.keep s k 0) (m 0)
  intro h y f
  obtain ⟨b,u⟩ := (miss_iff t).mp (h.keep f)
  have p := fun (i : ℕ) => alloc (max i b)
  suffices u : ∃ z, ∃ g : C.Arrow y z, At P (C.along A g (C.along A f a)) by
    simpa only [along_comp] using u
  apply C.build (x:=y) (fun {i _} g => P (A.map g ((C.along A f a) i)))
  intro n
  obtain ⟨d,l⟩ := p n
  let j := max b (max d n)
  obtain ⟨v,g,e,q⟩ := l ((C.along A f a) j) ((show d ≤ j by unfold j; omega).trans (y.enough j))
    (fun _ k z => u j (by unfold j; omega) k ((Nat.le_max_right _ _).trans z))
  exact ⟨j,by unfold j;omega,v,(Nat.le_max_left _ _).trans e,g,q⟩

#print axioms hit_iff_miss
end Scale
end GapStudy.Refutation
