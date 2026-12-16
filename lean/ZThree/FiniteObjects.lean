import ZThree.Compression

/-! A finite set of elements of a limit stage belongs to that
stage, for the internal notion of finiteness. This includes records
of nonstandard finite length. The partial enumeration need only
exist in the surrounding working scope.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {S : Space D} {a b y g k x : Obj D} {n : M.N}

def FiniteIn (W : Scope D) (a : Obj D) := ∃ i, Here i ∧ Covers W i a

def PartialImage (g a k b : Obj D) :=
  ∀ y, mem y b ↔ mem y a ∧ ∃ i, mem i k ∧ At g i y

theorem image_plain (u : W.has g) (t : W.has a) : LocalRelation W (PartialImage g a) := by
  intro X τ k b h v
  have e : Plain W τ (fun z => ∀ y, mem y (b z) → mem y a ∧ ∃ i, mem i (k z) ∧ At g i y) := by
    refine Plain.forallPart false v ?_
    intro Y υ π m y q
    refine (Plain.mem q (Mark.const t)).and (Plain.existsPart false (m.pull h) ?_)
    intro Z κ ρ l i p
    exact Plain.entry (Mark.const u) p (l.pull q)
  have l : Plain W τ (fun z => ∀ y, mem y a → ∀ i, mem i (k z) → At g i y → mem y (b z)) := by
    refine Plain.forallPart false (Mark.const t) ?_
    intro Y υ π m y q
    refine Plain.forallPart false (m.pull h) ?_
    intro Z κ ρ l i p
    exact (Plain.entry (Mark.const u) p (l.pull q)).imp (Plain.mem (l.pull q) ((m.trans l).pull v))
  exact (e.and l).congr fun _ =>
    ⟨fun ⟨j,t⟩ x => ⟨j x,fun ⟨a,_,h,b⟩ => t _ a _ h b⟩,
      fun d => ⟨fun _ => (d _).mp,fun _ a _ h b => (d _).mpr ⟨a,_,h,b⟩⟩⟩

theorem finite_in_stage (v : Numerical W) (d : W.has (ordinal S)) (s : Limit S)
    (w : counts D < S) (h : W.has a) (l : Sub a (level S)) (t : FiniteIn W a) :
    Inside S a := by
  obtain ⟨k,b,g,r,p⟩ := t
  obtain ⟨n,rfl⟩ := (numbers _).mp b
  let Q := fun i => ∃ b, mem b (level S) ∧ PartialImage g a i b
  have f : Predicate W Q := by
    intro X τ i t
    refine exMember (Mark.const (Scope.lower_level d)) ?_
    intro Y υ π m b q
    exact (image_plain r h (m.mark t) q).fast
  have m : ∀ j, Q (natObj D j) := by
    refine prev_induction v (f.sep v.omega) ?_ ?_
    · refine ⟨_,(mem_level _ _).mpr ((nat_inside D D.B.zero).up w.1),?_⟩
      exact fun y => iff_of_false (nat_zero y) (fun ⟨_,i,u,_⟩ => nat_zero i u)
    rintro j ⟨b,t,z⟩
    by_cases k : mem (natObj D j) (natObj D n) ∧ ∃ x, mem x a ∧ At g (natObj D j) x
    · obtain ⟨i,x,u,e⟩ := k
      have y := in_adj s ((mem_level _ _).mp t) ((mem_level _ _).mp (l x u))
      refine ⟨_,(mem_level _ _).mpr y,fun x' => ?_⟩
      rw [mem_adj,z]
      constructor
      · rintro (⟨q,d,m,l⟩|rfl)
        · exact ⟨q,_,(nat_succ _ _).mpr (.inl m),l⟩
        exact ⟨u,_,(nat_succ _ _).mpr (.inr rfl),e⟩
      rintro ⟨q,d,m,l⟩
      rcases (nat_succ _ _).mp m with a|rfl
      · exact .inl ⟨q,_,a,l⟩
      exact .inr (p.2 _ i _ q _ u l e)
    by_cases a' : mem (natObj D j) (natObj D n)
    · refine ⟨_,t,fun y => (z _).trans (and_congr_right fun q => exists_congr fun i => ?_)⟩
      rw [nat_succ]
      exact ⟨fun ⟨m,w⟩ => ⟨.inl m,w⟩,fun ⟨m,w⟩ =>
        ⟨m.resolve_right fun e => k ⟨a',_,q,e ▸ w⟩,w⟩⟩
    have cov : Sub (natObj D n) (natObj D j) := by
      rcases comparable (nat_ordinal D n) (nat_ordinal D j) with m|e|m
      · exact (nat_ordinal _ _).1 _ m
      · rw [e];exact .refl _
      exact (a' m).elim
    have eq : b=a := by
      refine extensional fun y => (z _).trans (and_iff_left_of_imp ?_)
      intro q
      obtain ⟨i,m,d⟩ := p.1 _ q
      exact ⟨_,cov _ m,d⟩
    refine ⟨_,t,fun y => ?_⟩
    rw [eq]
    apply Iff.symm
    exact and_iff_left_of_imp fun q =>
      (p.1 _ q).imp fun _ u => ⟨(nat_succ _ _).mpr (.inl (cov _ u.1)),u.2⟩
  obtain ⟨b,t,z⟩ := m n
  have e : b=a := extensional fun y => (z _).trans (and_iff_left_of_imp (p.1 y))
  exact e ▸ (mem_level _ _).mp t

#print axioms finite_in_stage
end GapStudy.ThreeSort.Local.Obj
