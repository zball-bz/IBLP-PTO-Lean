import Refutation.Force

/- Adapted from OneYTruth/ACA/Second.lean in Phyrion1343/WO-PTO-Lean
   b4dc246, Apache-2.0, see ../LICENSE-WO-PTO-Lean. The simultaneous
   renaming lemma now transports a persistent equivalence. -/
namespace GapStudy.Refutation.Language
open OneY.PairPTO.ACA.Second Formula Function
variable {S : Site} {A : Fibre S} (L : Language A) {w : S.W}
  {ρ σ : ℕ → A.D w} {p q : Formula}

theorem transfer {f g : ℕ → ℕ} (r : Ren f g p q)
    (a : ∀ i, p.free false i → L.same (ρ i) (σ (f i))) :
    L.force ρ p ↔ L.force σ q := by
  induction r generalizing w ρ σ with
  | eq =>
    have x := a _ ⟨rfl,Or.inl rfl⟩
    have y := a _ ⟨rfl,Or.inr rfl⟩
    have s {i j} (e : L.same (w:=w) i j) := (L.equiv w).symm e
    have t {i j k} (e : L.same (w:=w) i j) (d : L.same j k) := (L.equiv w).trans e d
    exact ⟨fun z => t (s x) (t z y),fun z => t x (t z (s y))⟩
  | rel => exact L.cong _ (a _ ⟨rfl,Or.inl rfl⟩) (a _ ⟨rfl,Or.inr rfl⟩)
  | mem => exact Iff.rfl
  | neg _ ih =>
    rw [force,force]
    exact forall_congr' fun _ => forall_congr' fun e =>
      not_congr (ih fun i t => L.incE e (a i t))
  | and _ _ ih jh =>
    exact and_congr (ih fun i h => a i (.inl h)) (jh fun i h => a i (.inr h))
  | @ex f g p q x y fresh _ ih =>
    rw [force,force]
    refine forall_congr' fun v => forall_congr' fun e => exists_congr fun u =>
      exists_congr fun d => exists_congr fun z => ih ?_
    intro i h
    by_cases b : i=x
    · subst i
      simp only [update_self]
      exact (L.equiv u).refl _
    rw [update_of_ne b,update_of_ne b,update_of_ne (fresh i h b)]
    exact L.incE (S.comp e d) (a i ⟨fun _ => b,h⟩)
  | exSet _ _ ih => exact ih fun i h => a i ⟨by simp,h⟩

theorem num {x y : ℕ} (r : Ren (update id x y) id p q) :
    L.force (update ρ x (ρ y)) p ↔ L.force ρ q := by
  apply L.transfer r
  intro i _
  by_cases h : i=x <;> simp [h] <;> exact (L.equiv _).refl _

theorem set {x y : ℕ} (r : Ren id (update id x y) p q) :
    L.force ρ p ↔ L.force ρ q := L.transfer r fun _ _ => (L.equiv _).refl _

theorem rename {x y : ℕ} (r : Ren (update id x y) id p q) (h : L.same (ρ x) (ρ y)) :
    L.force ρ p ↔ L.force ρ q := by
  apply L.transfer r
  intro i _
  by_cases b : i=x
  · subst i
    rwa [update_self]
  rw [update_of_ne b]
  exact (L.equiv _).refl _

theorem fresh (x : ℕ) (z : A.D w) (h : ¬ p.free false x) :
    L.force (update ρ x z) p ↔ L.force ρ p := by
  apply L.transfer (Ren.identity _)
  intro i a
  rw [update_of_ne (show i ≠ x by rintro rfl; exact h a)]
  exact (L.equiv _).refl _

def Fixed (ρ : ℕ → A.D w) (p : Formula) := L.force ρ p ∨ L.force ρ (.neg p)

theorem decide_one (ρ : ℕ → A.D w) (p : Formula) :
    ∃ v, ∃ f : S.Hom w v, L.Fixed (A.push f ρ) p := by
  by_cases h : L.force ρ (.neg p)
  · exact ⟨w,S.unit w,.inr (L.keep _ h)⟩
  by_contra b
  exact h fun {u} g t => b ⟨u,g,.inl t⟩

theorem decide_several (ρ : ℕ → A.D w) (ps : Finset Formula) :
    ∃ v, ∃ f : S.Hom w v, ∀ p ∈ ps, L.Fixed (A.push f ρ) p := by
  induction ps using Finset.induction_on with
  | empty => exact ⟨w,S.unit w,by simp⟩
  | @insert p ps _ ih =>
    obtain ⟨v,f,a⟩ := ih
    obtain ⟨u,g,b⟩ := L.decide_one (A.push f ρ) p
    refine ⟨u,S.comp f g,?_⟩
    rw [Fibre.push_comp]
    intro q m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact b
    exact (a q m).imp (L.keep g) (L.keep g)

open scoped Classical in
theorem truth (h : ∀ q ∈ p.atoms, L.Fixed ρ q) :
    L.Fixed ρ p ∧ (p.boolEval (fun q => decide (L.force ρ q)) = true ↔ L.force ρ p) := by
  induction p with
  | neg p ih =>
    obtain ⟨a,b⟩ := ih h
    constructor
    · rcases a with c|c
      · exact .inr fun _ f e => L.refute e (L.keep f c)
      exact .inl c
    simp only [boolEval,Bool.not_eq_true',← Bool.not_eq_true,b]
    exact ⟨fun n => a.resolve_left n, fun n => L.refute n⟩
  | and p q ih jh =>
    obtain ⟨a,b⟩ := ih fun _ m => h _ (Finset.mem_union_left _ m)
    obtain ⟨c,d⟩ := jh fun _ m => h _ (Finset.mem_union_right _ m)
    constructor
    · rcases a with a|a
      · rcases c with c|c
        · exact .inl ⟨a,c⟩
        exact .inr fun _ f e => c f e.2
      exact .inr fun _ f e => a f e.1
    simp only [boolEval,Bool.and_eq_true,b,d]
    exact Iff.rfl
  | _ => exact ⟨h _ (Finset.mem_singleton_self _),by simp [boolEval]⟩

theorem tautology (ρ : ℕ → A.D w) (e : p.taut) : L.force ρ p := by
  classical
  apply L.reg
  intro v f
  obtain ⟨u,g,h⟩ := L.decide_several (A.push f ρ) p.atoms
  refine ⟨u,g,?_⟩
  rw [Fibre.push_comp]
  exact (L.truth h).2.mp ((taut_iff p).mp e _)

end GapStudy.Refutation.Language
