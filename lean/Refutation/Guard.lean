import Refutation.Slots

/-! Free parameters and universal validity. -/
namespace GapStudy.Refutation.Worlds
open Function ThreeSort Tagged
variable {S : Site} (M : Worlds S) {w : S.W} {σ : ℕ → M.Val w}
  {s : Slots} {a : M.Args w} {m d : ℕ}

theorem guard_iff (s : Slots) (m : ℕ) (σ : ℕ → M.Val w) :
    M.lang.force σ (guards s m) ↔ ∀ i, i<m →
      M.tagOf (σ (s.n i)) = 0 ∧ M.tagOf (σ (s.r i)) = 1 ∧ M.tagOf (σ (s.f i)) = 2 := by
  induction m with
  | zero =>
    exact ⟨fun _ _ b => False.elim (Nat.not_lt_zero _ b),fun _ => M.refl_same _⟩
  | succ m ih =>
    rw [guards,Language.force,ih,Language.force,Language.force,
      M.tag_iff (by decide),M.tag_iff (by decide),M.tag_iff (by decide)]
    exact Nat.forall_lt_succ_right.symm

theorem read (h : M.lang.force σ (guards s m)) : ∃ a, M.Match s σ a m := by
  have b := (M.guard_iff _ _ _).mp h
  obtain ⟨n⟩ := M.num w
  obtain ⟨r⟩ := M.real w
  obtain ⟨c⟩ := M.fam w
  have u (i : ℕ) : ∃ x y z, i < m →
      σ (s.n i) = .n x ∧ σ (s.r i) = .r y ∧ σ (s.f i) = .c z := by
    by_cases p : i < m
    · obtain ⟨x,t⟩ := M.extractN _ (b i p).1
      obtain ⟨y,l⟩ := M.extractR _ (b i p).2.1
      obtain ⟨z,d⟩ := M.extractF _ (b i p).2.2
      exact ⟨x,y,z,fun _ => ⟨t,l,d⟩⟩
    exact ⟨n,r,c,fun e => (p e).elim⟩
  choose x y z t using u
  exact ⟨⟨x,y,z⟩,t⟩

theorem write (d m : ℕ) (a : M.Args w) : ∃ σ, M.Match (freeSlots d) σ a m := by
  let σ : ℕ → M.Val w := fun i =>
    let j := i - (d+2)
    if j % 3 = 0 then .n (a.n (j/3)) else
      if j % 3 = 1 then .r (a.r (j/3)) else .c (a.c (j/3))
  refine ⟨σ,fun i _ => ?_⟩
  have v (j : ℕ) (l : j < 3) : (d+2+3*i+j-(d+2)) % 3 = j ∧ (d+2+3*i+j-(d+2))/3 = i :=
    by omega
  have e := v 0 (by decide)
  have b := v 1 (by decide)
  have c := v 2 (by decide)
  simp only [Nat.add_zero] at e
  simp only [σ,freeSlots,e.1,e.2,b.1,b.2,c.1,c.2]
  simp

theorem guard (e : M.Match s σ a m) : M.lang.force σ (guards s m) := by
  rw [M.guard_iff]
  intro i b
  obtain ⟨x,y,z⟩ := e i b
  rw [x,y,z]
  exact ⟨rfl,rfl,rfl⟩

theorem statement_iff (p : Full) :
    M.lang.Valid (statement p) ↔ ∀ ⦃w⦄ (a : M.Args w), M.full a p := by
  constructor
  · intro h w a
    obtain ⟨σ,e⟩ := M.write (depth p) (width p) a
    exact (force_code p (free_fresh _) e).mp (M.lang.mp (h σ) (M.guard e))
  intro b w σ
  rw [statement,M.lang.imp]
  intro v f s
  obtain ⟨a,e⟩ := M.read s
  exact (force_code p (free_fresh _) e).mpr (b a)

theorem full_keep {v : S.W} (f : S.Hom w v) {p : Full} (b : M.full a p) :
    M.full (M.move f a) p := by
  obtain ⟨σ,e⟩ := M.write (depth p) (width p) a
  exact (force_code p (free_fresh _) (e.keep f)).mp
    (M.lang.keep f ((force_code p (free_fresh _) e).mpr b))

theorem full_reg {p : Full}
    (b : ∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u, M.full (M.move (S.comp f g) a) p) :
    M.full a p := by
  obtain ⟨σ,e⟩ := M.write (depth p) (width p) a
  apply (force_code p (free_fresh _) e).mp
  apply M.lang.reg
  intro v f
  obtain ⟨u,g,h⟩ := b f
  exact ⟨u,g,(force_code p (free_fresh _) (e.keep _)).mpr h⟩

end GapStudy.Refutation.Worlds
