import ZThree.StageStep

/-! The output of each generating instruction can be recognized
over the old set of objects. No quantification over formulas or
subsets of that set is involved. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {U : Scope D} {S : Space D}
    {X : Type} {τ : Input D X} {f g h : X → Obj D} {σ : X → ℕ → Obj D}

theorem on_stage (s : U.has (level S)) (p : Clause)
    (a : ∀ i, Mark U τ (fun w => σ w i)) :
    Fast U τ (fun w => On S (σ w) p) := by
  induction p generalizing X with
  | eq i j => exact (a i).eq (a j)
  | mem i j => exact (a i).mem (a j)
  | earlier i j => exact (a i).before (a j)
  | neg _ ih => exact (ih a).neg
  | and _ _ ih jh => exact (ih a).and (jh a)
  | ex i p ih =>
    simp only [On,←mem_level]
    refine exMember (Mark.const s) ?_
    intro Y υ π m y t
    refine ih (σ:=fun w => update (σ (π w)) i (y w)) ?_
    intro j
    by_cases e : j=i
    · simp only [e,update_self];exact t
    simp only [update_of_ne e];exact m.mark (a j)

theorem result_test (s : U.has (level S)) (p : Clause)
    (a : Mark U τ f) (b : Mark U τ g) (c : Mark U τ h) :
    Fast U τ (fun w => Result S p (f w) (g w) (h w)) := by
  have t : Fast U τ (fun w => ∀ z, mem z (h w) → mem z (level S)) := by
    refine allMember c ?_
    intro Y υ π m y q
    exact q.mem (Mark.const s)
  have q : Fast U τ (fun w => ∀ z, mem z (level S) →
      (mem z (h w) ↔ On S (values z (f w) (g w)) p)) := by
    refine allMember (Mark.const s) ?_
    intro Y υ π m y u
    refine (u.mem (m.mark c)).iff (on_stage s _ ?_)
    intro i
    unfold values
    split_ifs
    · exact u
    · exact m.mark a
    exact m.mark b
  refine (t.and q).congr fun x => ?_
  simp only [mem_level,Result]
  exact ⟨fun ⟨v,k⟩ z => ⟨fun m => ⟨v _ m,(k _ (v _ m)).mp m⟩,fun ⟨l,e⟩ => (k _ l).mpr e⟩,
    fun e => ⟨fun _ m => ((e _).mp m).1,fun _ l => (e _).trans (and_iff_right l)⟩⟩

def Adds (S : Space D) (p : List Clause) (x : Obj D) :=
  ∃ q ∈ p, ∃ a b, Inside S a ∧ Inside S b ∧ Result S q a b x

omit [Adequate D] in
theorem adds_cons {p : Clause} {q : List Clause} {x : Obj D} :
    Adds S (p::q) x ↔ (∃ a b, Inside S a ∧ Inside S b ∧ Result S p a b x) ∨ Adds S q x := by
  simp only [Adds,List.mem_cons]
  constructor
  · rintro ⟨t,rfl|m,e⟩
    · exact .inl e
    exact .inr ⟨t,m,e⟩
  rintro (h|⟨t,m,e⟩)
  · exact ⟨_,.inl rfl,h⟩
  exact ⟨t,.inr m,e⟩

theorem adds_test (s : U.has (level S)) (p : List Clause) (h : Mark U τ f) :
    Fast U τ (fun w => Adds S p (f w)) := by
  induction p with
  | nil => exact (h.eq h).neg.congr fun _ => by simp [Adds]
  | cons p q ih =>
    have d : Fast U τ (fun w => ∃ a, mem a (level S) ∧ ∃ b, mem b (level S) ∧
        Result S p a b (f w)) := by
      refine exMember (Mark.const s) ?_
      intro Y υ π m a t
      refine exMember (Mark.const s) ?_
      intro Z κ ρ n b u
      exact result_test s p (n.mark t) u ((m.trans n).mark h)
    refine (d.or ih).congr fun w => ?_
    rw [adds_cons]
    simp only [mem_level]
    exact or_congr (by grind) Iff.rfl

#print axioms result_test
#print axioms adds_test
end GapStudy.ThreeSort.Local.Obj
