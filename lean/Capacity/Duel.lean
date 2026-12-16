import Capacity.Table

/-! A fact can be opened only with the correct declaration. In the
negative direction a uniform bound permits the fact to be recorded. -/
namespace GapStudy.Refutation.Scale
variable {C : Scale} {A B : Fibre C.G} {x y : C.Seq}

def Reachable (V : Test A) {w} (a : A.D w) :=
  ∀ ⦃u⦄ (f : C.G.Hom w u), V (A.map f a)

structure Duel (C : Scale) {A : Fibre C.G} (V P Q : Test A) : Prop where
  openAt : ∀ ⦃w⦄ (a : A.D w), V a → P a → Q a → False
  save : ∀ b, ∃ d, ∀ ⦃w⦄ (a : A.D w), V a → d ≤ C.pay w → Absent (C:=C) Q a b →
      ∃ v, ∃ f : C.G.Hom w v, b ≤ C.pay v ∧ P (A.map f a)

variable {P Q V : Test A} {a : C.Stream A x}

theorem Duel.decide (d : Duel C (A:=A) V P Q) (s : A.Stable (@P)) (t : A.Stable (@Q))
    (v : ∀ ⦃y⦄ (f : C.Arrow x y), At (A:=A) V (C.along A f a)) :
    Hit P a ↔ Miss Q a := by
  constructor
  · intro h y f e
    obtain ⟨z,g,p⟩ := (h.keep f).now
    obtain ⟨u,k,q⟩ := (e.keep g).now
    have b := v (thenMap (thenMap f g) k)
    simp only [along_comp] at b
    exact d.openAt _ (b 0) (p.keep s k 0) (q 0)
  intro h y f
  obtain ⟨b,u⟩ := (miss_iff t).mp (h.keep f)
  suffices z : ∃ z, ∃ g : C.Arrow y z, At P (C.along A g (C.along A f a)) by
    simpa only [along_comp] using z
  apply C.build (x:=y) (fun {i _} g => P (A.map g ((C.along A f a) i)))
  intro n
  obtain ⟨k,l⟩ := d.save (max n b)
  let j := max b (max k n)
  obtain ⟨z,g,e,q⟩ := l _ (v f j) ((show k ≤ j by unfold j;omega).trans (y.enough j))
    (fun _ m z => u j (by unfold j;omega) m ((Nat.le_max_right _ _).trans z))
  exact ⟨j,by unfold j;omega,z,(Nat.le_max_left _ _).trans e,g,q⟩

theorem hit_iff {b : C.Stream B x} {T : Test B}
    (e : ∀ ⦃y⦄ (f : C.Arrow x y), At P (C.along A f a) ↔ At T (C.along B f b)) :
    Hit P a ↔ Hit T b := by
  exact forall_congr' fun _ => forall_congr' fun f => exists_congr fun _ =>
    exists_congr fun g => e (thenMap f g)

theorem hit_and (s : A.Stable (@P)) : Hit (A:=A) (fun {_} z => P z ∧ Q z) a ↔
    Hit P a ∧ Hit Q a := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => Hit.join s h.1 h.2⟩
  · intro y f
    obtain ⟨u,g,t⟩ := h f
    exact ⟨u,g,fun i => (t i).1⟩
  intro y f
  obtain ⟨u,g,t⟩ := h f
  exact ⟨u,g,fun i => (t i).2⟩

theorem late_hit (p : ℕ → Prop) (e : ∀ ⦃y⦄ (f : C.Arrow x y) (i : ℕ),
    P (C.along A f a i) ↔ p (f.ix i)) : Hit P a ↔ Late p := by
  constructor
  · intro h
    apply C.late_reg x
    intro y f
    obtain ⟨u,g,t⟩ := h f
    exact ⟨u,g,0,fun i _ => (e (thenMap f g) i).mp (t i)⟩
  rintro ⟨b,h⟩ y f
  let k := fun i => max b i
  let g := C.sub y k (fun _ => Nat.le_max_right _ _)
  exact ⟨_,g,fun i => (e _ i).mpr (h _ ((Nat.le_max_left b i).trans (f.le _)))⟩

theorem miss_of_at (t : A.Stable (@P)) :
    Miss P a ↔ ∀ ⦃y⦄ (f : C.Arrow x y), ¬At P (C.along A f a) := by
  constructor
  · exact fun h _ f b => h f (b.hit t)
  intro h y f b
  obtain ⟨u,g,e⟩ := b.now
  exact h (thenMap f g) (by rwa [along_comp])

theorem Hit.dense {b : C.Stream B x} {T : Test B}
    (h : Hit P a) (e : ∀ ⦃y⦄ (f : C.Arrow x y), At P (C.along A f a) →
      Hit T (C.along B f b)) : Hit T b := by
  apply Hit.reg
  intro y f
  obtain ⟨u,g,d⟩ := h f
  exact ⟨u,g,e _ d⟩

#print axioms Duel.decide
end GapStudy.Refutation.Scale
