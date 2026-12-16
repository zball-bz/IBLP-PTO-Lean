import ZThree.SmallSets

/-!
The selected first uncountable cardinal is a limit and no internally
countable set of smaller ordinals is cofinal in it. All ordinal
comparisons in the proof are comparisons in the interpreted model.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {κ a b x : Obj D} {r : ℕ} {S : Space D}

theorem Working.small (h : Working W r κ) (e : mem x κ) : Countable W x :=
  h.first.2.2.2 x e

theorem Working.not_small (h : Working W r κ) : ¬ Countable W κ := h.first.2.2.1

theorem Working.member_iff (h : Working W r κ) (o : Ordinal x) :
    mem x κ ↔ Countable W x := by
  refine ⟨h.small,fun c => ?_⟩
  rcases comparable o h.first.2.1 with m|e|m
  · exact m
  · exact (h.not_small (e ▸ c)).elim
  exact (h.not_small (c.sub (o.1 _ m))).elim

theorem Working.omega_lt (h : Working W r κ) : mem (omegaObj D) κ :=
  (h.member_iff (ordinal_ord _)).mpr (Covers.refl h.numbers.omega)

theorem Working.succ_lt (h : Working W (r+1) κ) (e : mem x κ) : mem (adj x x) κ := by
  have v := Scope.down h.first.1 e
  exact (h.member_iff (ord_adj (member_ord h.first.2.1 e))).mpr
    (countable_adj h.numbers h.schemas v v (h.small e))

theorem Working.is_limit (h : Working W (r+1) (ordinal S)) : Limit S := by
  obtain ⟨i,p,_⟩ := (trace S _).mp (h.omega_lt)
  refine ⟨⟨i,p⟩,?_⟩
  intro i a
  have m := h.succ_lt (ordinal_lt.mpr (at_lt a))
  obtain ⟨j,b,e⟩ := (trace _ _).mp m
  refine ⟨j,b,(at_lt_at a b).mp (ordinal_lt.mp ?_)⟩
  rw [e]
  exact self_adj _

theorem Working.bound (h : Working W (r+1) κ) (u : W.has a)
    (p : Countable W a) (t : ∀ x, mem x a → mem x κ) :
    ∃ b, mem b κ ∧ ∀ x, mem x a → mem x b := by
  have c := countable_union h.schemas h.numbers u p fun x m => h.small (t x m)
  have l : ∃ x, mem x κ ∧ ¬mem x (union a) := by
    by_contra! n
    exact h.not_small (c.sub n)
  obtain ⟨x,d,e⟩ := l
  refine ⟨_,h.succ_lt d,?_⟩
  intro y m
  rw [mem_adj]
  rcases comparable (member_ord h.first.2.1 (t y m)) (member_ord h.first.2.1 d) with w|w|w
  · exact .inl w
  · exact .inr w
  exact (e ((mem_union _ _).mpr ⟨_,m,w⟩)).elim

theorem Working.bound_relation {R : Obj D → Obj D → Prop} (h : Working W (r+1) κ)
    (u : W.has a) (p : Countable W a) (d : Link W R)
    (s : ∀ x, mem x a → ∀ y, mem y κ → ∀ z, mem z κ → R x y → R x z → y=z) :
    ∃ b, mem b κ ∧ ∀ x, mem x a → ∀ y, mem y κ → R x y → mem y b := by
  have q : Predicate W (fun y => ∃ x, mem x a ∧ R x y) := by
    intro X τ y t
    refine exMember (Mark.const u) ?_
    intro Y υ π m x k
    exact d k (m.mark t)
  obtain ⟨g,v,e⟩ := q.sep h.first.1
  have l : ∀ y, mem y g → mem y κ := fun _ m => ((e _).mp m).1
  have c := CoveredOfImage d h.numbers.omega u v p
    (fun _ m => ((e _).mp m).2)
    (fun _ m _ n _ r => s _ m _ (l _ n) _ (l _ r))
  obtain ⟨b,t,w⟩ := h.bound v c l
  exact ⟨b,t,fun x u _ m d => w _ ((e _).mpr ⟨m,x,u,d⟩)⟩

#print axioms Working.is_limit
#print axioms Working.bound
#print axioms Working.bound_relation
end GapStudy.ThreeSort.Local.Obj
