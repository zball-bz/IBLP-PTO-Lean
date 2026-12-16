import Refutation.Tagged
import ThreeSort.Statements

namespace GapStudy.Refutation
open OneY.PairPTO.ACA.Second Formula Function ThreeSort Tagged
variable {S : Site} {w v : S.W}

theorem Language.both {A : Fibre S} (L : Language A) (σ : ℕ → A.D w) (p q : Formula) :
    L.force σ (Tagged.both p q) ↔
      ∀ ⦃v⦄ (f : S.Hom w v), (L.force (A.push f σ) p ↔ L.force (A.push f σ) q) := by
  rw [Tagged.both,force,imp,imp]
  exact ⟨fun h _ f => ⟨h.1 f,h.2 f⟩,fun h => ⟨fun _ f => (h f).mp,fun _ f => (h f).mpr⟩⟩

theorem Language.local_both {A : Fibre S} (L : Language A) {σ : ℕ → A.D w} {p q : Formula}
    (h : L.force σ (Tagged.both p q)) : L.force σ p ↔ L.force σ q :=
  ⟨L.mp h.1,L.mp h.2⟩

namespace Worlds
variable (M : Worlds S)

theorem sorted_all {k : ℕ} (l : k < 3) (σ : ℕ → M.Val w) (i : ℕ) (p : Formula) :
    M.lang.force σ (sortedAll k i p) ↔ ∀ ⦃v⦄ (f : S.Hom w v) (x : M.Val v),
      M.tagOf x = k → M.lang.force (update (M.union.push f σ) i x) p := by
  rw [sortedAll,M.lang.all]
  constructor
  · intro h v f x b
    apply M.lang.mp (h f x)
    rw [M.tag_iff l,update_self]
    exact b
  intro h v f x
  rw [M.lang.imp]
  intro u g b
  rw [M.tag_iff l,Fibre.push_update,update_self,M.union_map,M.send_tag] at b
  rw [Fibre.push_update,M.union_map]
  simpa only [Fibre.push_comp] using h (S.comp f g) (M.send g x) (by rw [M.send_tag,b])

theorem extractN (x : M.Val w) (h : M.tagOf x = 0) : ∃ z, x = .n z := by
  cases x <;> simp_all [tagOf]
theorem extractR (x : M.Val w) (h : M.tagOf x = 1) : ∃ z, x = .r z := by
  cases x <;> simp_all [tagOf]
theorem extractF (x : M.Val w) (h : M.tagOf x = 2) : ∃ z, x = .c z := by
  cases x <;> simp_all [tagOf]

theorem sortedN (σ : ℕ → M.Val w) (i : ℕ) (p : Formula) :
    M.lang.force σ (sortedAll 0 i p) ↔ ∀ ⦃v⦄ (f : S.Hom w v) (x : M.N.D v),
      M.lang.force (update (M.union.push f σ) i (.n x)) p := by
  rw [M.sorted_all (by decide)]
  refine ⟨fun h _ f x => h f (.n x) rfl,?_⟩
  intro h v f x e
  obtain ⟨x,rfl⟩ := M.extractN x e
  exact h f x

theorem sortedR (σ : ℕ → M.Val w) (i : ℕ) (p : Formula) :
    M.lang.force σ (sortedAll 1 i p) ↔ ∀ ⦃v⦄ (f : S.Hom w v) (x : M.R.D v),
      M.lang.force (update (M.union.push f σ) i (.r x)) p := by
  rw [M.sorted_all (by decide)]
  refine ⟨fun h _ f x => h f (.r x) rfl,?_⟩
  intro h v f x e
  obtain ⟨x,rfl⟩ := M.extractR x e
  exact h f x

theorem sortedF (σ : ℕ → M.Val w) (i : ℕ) (p : Formula) :
    M.lang.force σ (sortedAll 2 i p) ↔ ∀ ⦃v⦄ (f : S.Hom w v) (x : M.F.D v),
      M.lang.force (update (M.union.push f σ) i (.c x)) p := by
  rw [M.sorted_all (by decide)]
  refine ⟨fun h _ f x => h f (.c x) rfl,?_⟩
  intro h v f x e
  obtain ⟨x,rfl⟩ := M.extractF x e
  exact h f x

theorem extNow {k : ℕ} (hk : k < 2) {σ : ℕ → M.Val w}
    (x : M.tagOf (σ 0) = k+1) (y : M.tagOf (σ 1) = k+1)
    (p : M.lang.force σ (sortedAll k 2 (both (.rel (3+k) 2 0) (.rel (3+k) 2 1)))) :
    M.lang.force σ (.eq 0 1) := by
  change M.same (σ 0) (σ 1)
  have a := (M.sorted_all (by omega : k < 3) _ _ _).mp p
  have b (v) (f : S.Hom w v) (z : M.Val v) (t : M.tagOf z = k) :
      M.tagRel (3+k) z (M.send f (σ 0)) ↔ M.tagRel (3+k) z (M.send f (σ 1)) := by
    have d := M.lang.local_both (a f z t)
    simpa (disch:=decide) only [Language.force,update_self,update_of_ne,
      Fibre.push_apply,union_map] using d
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · obtain ⟨X,a⟩ := M.extractR _ x
    obtain ⟨Y,c⟩ := M.extractR _ y
    rw [a,c] at b ⊢
    exact fun _ f z => b _ f (.n z) rfl
  obtain ⟨X,a⟩ := M.extractF _ x
  obtain ⟨Y,c⟩ := M.extractF _ y
  rw [a,c] at b ⊢
  exact fun _ f z => b _ f (.r z) rfl

theorem ext_valid {k : ℕ} (e : k < 2) : M.lang.Valid (extAx k) := by
  intro w σ
  rw [extAx,M.lang.imp]
  intro u f a
  rw [M.lang.imp]
  intro v g b
  rw [M.lang.imp]
  intro t h c
  apply M.extNow e _ _ c
  · exact (M.tag_iff (by omega : k+1<3) _ _).mp (M.lang.keep h (M.lang.keep g a))
  exact (M.tag_iff (by omega : k+1<3) _ _).mp (M.lang.keep h b)

theorem shape {p : Formula} (h : Shape p) : M.lang.Valid p := by
  cases h with
  | extR => exact M.ext_valid (by decide)
  | extF => exact M.ext_valid (by decide)
  | existN =>
    intro w σ
    obtain ⟨n⟩ := M.num w
    apply M.lang.add (x:=Val.n n)
    rw [M.tag_iff (by decide),update_self]; rfl
  | existR =>
    intro w σ
    obtain ⟨x⟩ := M.real w
    apply M.lang.add (x:=Val.r x)
    rw [M.tag_iff (by decide),update_self]; rfl
  | existF =>
    intro w σ
    obtain ⟨c⟩ := M.fam w
    apply M.lang.add (x:=Val.c c)
    rw [M.tag_iff (by decide),update_self]; rfl

#print axioms shape
end Worlds
end GapStudy.Refutation
