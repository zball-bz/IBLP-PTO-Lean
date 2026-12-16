import Capacity.Hit
import Refutation.Pair

/-! Numerical tests at a sequence are precisely eventual truth. -/
namespace GapStudy.Refutation
namespace Scale
variable (C : Scale) {x y z : C.Seq}

abbrev num : Fibre C.G where
  D _ := ℕ
  map _ t := t
  one _ := rfl
  two _ _ _ := rfl

def Late (p : ℕ → Prop) := ∃ b, ∀ i, b ≤ i → p i

theorem Late.and {p q : ℕ → Prop} (h : Late p) (k : Late q) :
    Late (fun i => p i ∧ q i) := by
  obtain ⟨b,l⟩ := h
  obtain ⟨d,t⟩ := k
  exact ⟨max b d,fun i a => ⟨l i (by omega),t i (by omega)⟩⟩

theorem Late.mono {p q : ℕ → Prop} (h : Late p) (g : ∀ i, p i → q i) :
    Late q := by
  obtain ⟨b,l⟩ := h
  exact ⟨b,fun i t => g i (l i t)⟩

theorem Late.one {p q : ℕ → Prop} (h : Late (fun i => p i ∧ q i)) : Late p :=
  h.mono fun _ e => e.1

theorem Late.two {p q : ℕ → Prop} (h : Late (fun i => p i ∧ q i)) : Late q :=
  h.mono fun _ e => e.2

theorem Late.reindex {p : ℕ → Prop} (h : Late p) {k : ℕ → ℕ} (t : ∀ i, i ≤ k i) :
    Late (fun i => p (k i)) := by
  obtain ⟨b,l⟩ := h
  exact ⟨b,fun i e => l _ (e.trans (t i))⟩

theorem cofinal {p : ℕ → Prop} (h : ¬Late p) :
    ∃ k : ℕ → ℕ, (∀ i, i ≤ k i) ∧ ∀ i, ¬ p (k i) := by
  have e (b) : ∃ i, b ≤ i ∧ ¬ p i := by
    by_contra l
    exact h ⟨b,fun i e => Classical.byContradiction fun d => l ⟨i,e,d⟩⟩
  choose k l t using e
  exact ⟨k,l,t⟩

theorem late_reg (x : C.Seq) (p : ℕ → Prop) (h : ∀ ⦃y⦄ (f : C.Arrow x y),
    ∃ z, ∃ g : C.Arrow y z, Late (fun i => p (f.ix (g.ix i)))) : Late p := by
  by_contra e
  obtain ⟨k,d,u⟩ := cofinal e
  obtain ⟨z,g,b,a⟩ := h (C.sub x k d)
  exact u (g.ix b) (a b le_rfl)

theorem late_neg (x : C.Seq) (p : ℕ → Prop) :
    Late (fun i => ¬ p i) ↔ ∀ ⦃y⦄ (f : C.Arrow x y), ¬Late (fun i => p (f.ix i)) := by
  constructor
  · intro h y f l
    obtain ⟨b,t⟩ := (h.reindex f.le).and l
    exact (t b le_rfl).1 (t b le_rfl).2
  intro h
  by_contra l
  obtain ⟨k,d,u⟩ := cofinal l
  exact h (C.sub x k d) ⟨0,fun i _ => not_not.mp (u i)⟩

abbrev numbers := C.lift C.num

def compare (p : ℕ → ℕ → Prop) : Binary C.numbers C.numbers where
  app x y := Late fun i => p (x i) (y i)
  keep f _ _ h := h.reindex f.le
  reg {x} a b e := C.late_reg x (fun i => p (a i) (b i)) e

theorem compare_equiv (x : C.Seq) : Equivalence ((C.compare Eq).app (w:=x)) where
  refl _ := ⟨0,fun _ _ => rfl⟩
  symm t := Late.mono t fun _ e => e.symm
  trans a b := Late.mono (Late.and a b) fun _ e => e.1.trans e.2

theorem compare_cong {a a' b b' : C.numbers.D x} (p : ℕ → ℕ → Prop)
    (e : (C.compare Eq).app a a') (t : (C.compare Eq).app b b') :
    (C.compare p).app a b ↔ (C.compare p).app a' b' := by
  have u := Late.and e t
  constructor
  · intro h
    apply Late.mono (u.and h)
    rintro i ⟨⟨f,g⟩,a⟩
    rwa [← f,← g]
  intro h
  apply Late.mono (u.and h)
  rintro i ⟨⟨f,g⟩,a⟩
  rwa [f,g]

end Scale
end GapStudy.Refutation
