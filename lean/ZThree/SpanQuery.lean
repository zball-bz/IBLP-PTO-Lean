import ZThree.SpanSymbols

/-! Induction on the query over the already computed smaller table.
The induction on ranks is a separate internal induction. For
negation and existence every further strengthening is retained.
-/
namespace GapStudy.ThreeSort.Local.Obj.Span
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G a p b x y i : Obj D} {φ ψ : Query}
    (U : Span W K A P G φ)

theorem restricted_compare (k : U.Below b) (m : Here i) (q : U.PriorRows b i)
    (ψ : Query) (σ : ℕ → Obj D) (h : ∀ j, Inside U.B (σ j)) (u : Stronger P U.r p) :
    ψ.Below P (level U.B) b (Signals W K G U.small b i) σ p ↔
      ψ.Restricted U.t (U.up b) (BoundedSymbols W K A G U.big (U.up b) i) (U.j ∘ σ) U.r := by
  induction ψ generalizing σ p with
  | eq j l => exact (U.inv.inject (h j) (h l)).symm
  | mem j l => exact (U.inv.member U.matchUp.toCondensed (h j) (h l)).symm
  | order j l => exact (U.inv.order U.matchUp.toCondensed (h j) (h l)).symm
  | relation n j l => exact U.signal_compare k m q (h j) (h l) u n
  | and _ _ ih jh => exact and_congr (ih _ h u) (jh _ h u)
  | neg _ ih =>
    rw [Query.Below,Query.Restricted]
    exact ⟨fun d a => d ⟨_,u.1,.refl _,(ih _ h u).mpr a⟩,
      fun t ⟨_,l,b,r⟩ => t ((ih _ h (u.trans ⟨l,b⟩)).mp r)⟩
  | ex j z ih =>
    have v (x) (l : Inside U.B x) (r) (d : Stronger P U.r r) :
        z.Below P (level U.B) b (Signals W K G U.small b i) (update σ j x) r ↔
        z.Restricted U.t (U.up b) (BoundedSymbols W K A G U.big (U.up b) i)
          (update (U.j ∘ σ) j (U.j x)) U.r := by
      have e : update (U.j ∘ σ) j (U.j x) = U.j ∘ update σ j x := by
        funext t
        by_cases m : t=j <;> simp [m]
      rw [e]
      refine ih _ ?_ d
      intro t
      by_cases y : t=j
      · simpa [y] using l
      rw [update_of_ne y]
      exact h _
    rw [Query.Below,Query.Restricted]
    constructor
    · intro w
      obtain ⟨r,d,x,l,a,e⟩ := w.hit u.1
      have t := (mem_level _ _).mp l
      exact ⟨_,U.inv.into _ t,(U.upper_order k t).mpr a,(v _ t _ (u.trans d)).mp e⟩
    rintro ⟨y,l,a,e⟩ r t z
    have d := U.matchUp.iso.image _ ⟨l,U.matchUp.inside l⟩
    rw [←U.inv.undo U.matchUp.toCondensed l] at a e
    exact ⟨r,t,.refl _,_,(mem_level _ _).mpr d,(U.upper_order k d).mp a,
      (v _ d _ (u.trans ⟨t,z⟩)).mpr e⟩

theorem small_query (k : U.Below b) (m : Here i) (q : U.PriorRows b i)
    (h : Inside U.B x) (u : Stronger P U.r p) (ψ : Query)
    {S : Space D} (e : ordinal S=b) :
    ψ.Force P (level S) (Signals W K G U.small b i) (inputs i x) p ↔
    ψ.Restricted U.t (U.up b) (BoundedSymbols W K A G U.big (U.up b) i)
      (inputs i (U.j x)) U.r := by
  have f (n) : Inside U.B (inputs i x n) := by
    unfold inputs
    split
    · exact U.count_here m
    exact h
  have w : U.j ∘ inputs i x=inputs i (U.j x) := by
    funext z
    simp [inputs,apply_ite U.j,U.omega_fix m]
  have t := U.restricted_compare k m q ψ _ f u
  rw [w] at t
  refine Iff.trans ?_ t
  apply Iff.symm
  refine Query.restrict_force ?_ (fun _ _ _ _ _ _ => Iff.rfl) _ ?_ _ ψ
  · intro y
    have r : S ≤ U.B := by
      rcases k with l|l
      · exact (ordinal_lt.mp (e.symm ▸ l)).1
      exact (ordinal_eq.mp (e.trans l)).1
    rw [←e,level_order S]
    exact (and_iff_right_of_imp fun t =>
      (mem_level _ _).mpr (((before_ordinal _ _).mp t).up r)).symm
  exact fun i => (mem_level _ _).mpr (f i)

#print axioms small_query
end GapStudy.ThreeSort.Local.Obj.Span
