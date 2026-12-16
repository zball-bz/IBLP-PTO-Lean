import ZThree.Assignments

/-! The countable decision theorem with the ordinary small-stage
interpretation. It holds for all assignments from the small stage
and every further strengthening of the final condition. The extra
relations are read by transport at that final condition.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B L : Space D} {P t p q r a : Obj D}
    {f j : Obj D → Obj D} {F : Symbols D} {φ : Query}

def transported (F : Symbols D) (j : Obj D → Obj D) : Symbols D :=
  fun i x y p => F i (j x) (j y) p

theorem Lift.sat (C : Condensed W A B t f) (J : Lift W B t f j)
    (F : Symbols D) (q : Obj D) (φ : Query) (σ : ℕ → Obj D) (h : ∀ i, Inside B (σ i)) :
    Query.Sat t F (j ∘ σ) q φ ↔ Query.Sat (level B) (transported F j) σ q φ := by
  induction φ generalizing σ with
  | eq i k => exact J.inject (h i) (h k)
  | mem i k => exact J.member C (h i) (h k)
  | order i k => exact J.order C (h i) (h k)
  | relation => rfl
  | neg _ ih => exact not_congr (ih _ h)
  | and _ _ ih jh => exact and_congr (ih _ h) (jh _ h)
  | ex i φ ih =>
    have w (x) (u : Inside B x) :
        Query.Sat t F (update (j ∘ σ) i (j x)) q φ ↔
          Query.Sat (level B) (transported F j) (update σ i x) q φ := by
      have e : update (j ∘ σ) i (j x) = j ∘ update σ i x := by
        funext k
        by_cases l : k=i <;> simp [l]
      rw [e]
      refine ih _ ?_
      intro k
      by_cases l : k=i
      · simpa [l] using u
      rw [update_of_ne l];exact h _
    rw [Query.Sat,Query.Sat]
    constructor
    · rintro ⟨x,a,b⟩
      have n := C.iso.image _ ⟨a,C.inside a⟩
      exact ⟨_,(mem_level _ _).mpr n,(w _ n).mp (by rw [J.undo C a];exact b)⟩
    rintro ⟨x,a,b⟩
    have n := (mem_level _ _).mp a
    exact ⟨_,J.into _ n,(w _ n).mpr b⟩

def DecidesList (P : Obj D) (A B : Space D) (F : Symbols D) (j : Obj D → Obj D)
    (r : Obj D) (ps : List Query) :=
  ∀ φ ∈ ps, ∀ σ : ℕ → Obj D, (∀ i, Inside B (σ i)) →
    ∀ u, Stronger P r u → (Query.Force P (level A) F (j ∘ σ) u φ ↔
      Query.Sat (level B) (transported F j) σ r φ)

theorem Synchronizes.decides (h : Synchronizes W K A B L P t f q r)
    (J : Lift W B t f j) {ps : List Query} (d : ∀ φ ∈ ps, Agreement P (level A) F φ t q) :
    DecidesList P A B F j r ps := by
  intro φ m σ k u l
  exact (d _ m (j ∘ σ) (fun i => J.into _ (k i)) _ h.extension _ l).trans
    (J.sat h.toCondensed F r φ σ k)

theorem Forcing.decision (d : Forcing W K P) (u : W.has (ordinal A)) (l : High W K (ordinal A))
    (w : W.has a) (m : Sub a (level A)) (b : Countable W a) (k : mem p P)
    (h : Tables W P F) (ps : List Query) {G : Obj D → Prop}
    (g : Demand W (level A) (omegaObj D) G) :
    ∃ B L t f j q r, Synchronizes W K A B L P t f q r ∧ Lift W B t f j ∧
      Sub a t ∧ Sub p q ∧ G t ∧ DecidesList P A B F j r ps := by
  obtain ⟨s,v,_⟩ := (high_iff u).mp l
  have n := d.data.numbers
  have t := stage_setting d.data.schemas n s (Scope.lower_level u) n.reservoir
  have e : Sub P (level A) := fun _ h => (mem_level _ _).mpr ((d.inside h).up v.1)
  have j := meet_list t d.has e h ps
  obtain ⟨B,L,x,f,q,r,C,a',p',D,g⟩ := d.synchronize u l (j.and t (g.toGoal P)) w m b k
  obtain ⟨i,r'⟩ := C.toCondensed.inverse
  exact ⟨B,L,x,f,i,q,r,C,r',a',p',g,C.decides r' D⟩

#print axioms Forcing.decision
#print axioms Synchronizes.decides
end GapStudy.ThreeSort.Local.Obj
