import ZThree.CountableUnion

/-! Basic cardinal estimates for partial enumerations, including
adjunction and binary union. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {μ a b x y : Obj D} {r : ℕ}

def TwoIndices (μ : Obj D) := ∃ i j, mem i μ ∧ mem j μ ∧ i≠j

theorem omega_indices (D : Basis M) [Adequate D] : TwoIndices (omegaObj D) :=
  ⟨_,_,nat_mem _ D.B.zero,nat_mem _ D.B.one,fun e =>
    D.B.ar.succ_ne _ (nat_inj D e.symm)⟩

theorem covers_double (m : TwoIndices μ) (u : W.has μ) (p : W.has x) (q : W.has y) :
    Covers W μ (dbl x y) := by
  obtain ⟨i,j,h,k,t⟩ := m
  let R := fun a b => (a=i ∧ b=x) ∨ (a=j ∧ b=y)
  have d : Link W R := fun s r =>
    ((s.eq (Mark.const (Scope.down u h))).and (r.eq (Mark.const p))).or
      ((s.eq (Mark.const (Scope.down u k))).and (r.eq (Mark.const q)))
  refine d.covers u (Scope.dbl p q) ?_ ?_
  · intro z l
    rcases (mem_dbl _ _ _).mp l with rfl|rfl
    · exact ⟨_,h,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,k,.inr ⟨rfl,rfl⟩⟩
  intro a _ b _ c _ e f
  unfold R at *
  grind

theorem covers_adj (n : TwoIndices μ) (v : Pairable W μ) (s : Schemas W (r+1))
    (p : W.has a) (q : W.has x) (l : Covers W μ a) :
    Covers W μ (adj a x) := by
  have d := Scope.dbl q q
  refine union_cover s v (Scope.dbl p d) (covers_double n v.1 p d) ?_
  intro y h
  rcases (mem_dbl _ _ _).mp h with rfl|rfl
  · exact l
  exact covers_double n v.1 q q

theorem covers_union_two (n : TwoIndices μ) (v : Pairable W μ) (s : Schemas W (r+1))
    (p : W.has a) (q : W.has b) (l : Covers W μ a) (k : Covers W μ b) :
    Covers W μ (union (dbl a b)) := by
  refine union_cover s v (Scope.dbl p q) (covers_double n v.1 p q) ?_
  intro y h
  rcases (mem_dbl _ _ _).mp h with rfl|rfl
  · exact l
  exact k

theorem countable_adj (n : Numerical W) (s : Schemas W (r+1)) (p : W.has a)
    (q : W.has x) (l : Countable W a) : Countable W (adj a x) :=
  covers_adj (omega_indices _) n.pairable s p q l

theorem subset_union {x y z : Obj D} :
    mem z (union (dbl x y)) ↔ mem z x ∨ mem z y := by
  rw [mem_union]
  constructor
  · rintro ⟨a,h,m⟩
    rcases (mem_dbl _ _ _).mp h with rfl|rfl
    · exact .inl m
    exact .inr m
  rintro (l|l)
  · exact ⟨_,(mem_dbl _ _ _).mpr (.inl rfl),l⟩
  exact ⟨_,(mem_dbl _ _ _).mpr (.inr rfl),l⟩

theorem CoveredOfImage {R : Obj D → Obj D → Prop}
    (d : Link W R) (u : W.has μ) (p : W.has a) (q : W.has b)
    (t : Covers W μ a) (s : ∀ y, mem y b → ∃ x, mem x a ∧ R x y)
    (h : ∀ x, mem x a → ∀ y, mem y b → ∀ z, mem z b → R x y → R x z → y=z) :
    Covers W μ b :=
  t.trans (d.covers p q s h) u p q

#print axioms countable_adj
end GapStudy.ThreeSort.Local.Obj
