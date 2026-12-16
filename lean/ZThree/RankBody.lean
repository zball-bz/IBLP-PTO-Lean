import ZThree.ForceCost

/-! The truth predicate of one fixed rank equation. Slot and
input are its two designated free coordinates. The supplied
predecessor set removes all quantification over the proper class
of stages. -/
namespace GapStudy.ThreeSort.Local.Obj.Clock
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S : Space D} {P G g h b i x p v z : Obj D} {φ : Query}
    {X : Type} {τ : Input D X} {a c d e k l : X → Obj D}

def inputs (i x : Obj D) (j : ℕ) := if j=0 then i else x

def WithSet (W : Scope D) (K : Space D) (P G : Obj D) (φ : Query)
    (g b i x p v : Obj D) := Query.Force P v (Signals W K G g b i) (inputs i x) p φ

def Body (W : Scope D) (K : Space D) (P G : Obj D) (φ : Query) (g b i x p : Obj D) :=
  Position W K b p ∧ ∃ v, W.has v ∧ PredSet b v ∧ WithSet W K P G φ g b i x p v

theorem body_at (d : W.has v) (r : PredSet b v) :
    Body W K P G φ g b i x p ↔ Position W K b p ∧ WithSet W K P G φ g b i x p v := by
  refine and_congr Iff.rfl ⟨?_,fun t => ⟨v,d,r,t⟩⟩
  rintro ⟨u,_,k,w⟩
  exact k.unique r ▸ w

theorem body_level (t : W.has (ordinal S)) :
    Body W K P G φ g (ordinal S) i x p ↔ Position W K (ordinal S) p ∧
      Query.Force P (level S) (Signals W K G g (ordinal S) i) (inputs i x) p φ :=
  body_at (Scope.lower_level t) (level_order S)

theorem body_local (o : Ordinal z) (k : mem (pair b i) (Clock z))
    (r : Align (Clock z) Earlier (pair b i) g h) :
    Body W K P G φ g b i x p ↔ Body W K P G φ h b i x p := by
  unfold Body WithSet
  rw [signals_eq W K G o k r]

omit [OrderedBasis D] in
theorem marked_inputs (u : Mark W τ a) (v : Mark W τ c) :
    Marked W τ (fun z => inputs (a z) (c z)) := by
  intro i
  dsimp only [inputs]
  split_ifs <;> assumption

theorem body_delta (H : Gauge W K P G) (φ : Query)
    (w : Mark W τ a) (t : Mark W τ c) (u : Mark W τ d) (y : Mark W τ e) (m : Mark W τ k) :
    Delta W 1 τ (fun z => Body W K P G φ (a z) (c z) (d z) (e z) (k z)) := by
  let F := fun z v => WithSet W K P G φ (a z) (c z) (d z) (e z) (k z) v
  have r : Delta W 1 (extra τ) (fun z => F z.1 z.2) :=
    H.force_delta w.fst t.fst u.fst (Mark.snd _ _) m.fst (marked_inputs u.fst y.fst) φ
  refine (H.position_delta t m).and H.rules ?_
  rintro (_|_)
  · refine oneEx ?_
    intro Y υ π n v h
    exact H.rules.both ((pred_plain (n.pull t) h).grade _ _) ((r false).comp (n.bind h))
  have q : Grade W true 1 τ (fun z => ∀ v, W.has v → PredSet (c z) v → F z v) := by
    refine oneAll ?_
    intro Y υ π n v h
    exact (H.rules.either ((pred_plain (n.pull t) h).neg.grade _ _)
      ((r true).comp (n.bind h))).congr fun _ _ => by tauto
  refine q.congr ?_
  intro z b
  constructor
  · intro p
    obtain ⟨v,h,l⟩ := pred_exists (t.active b)
    exact ⟨v,h,l,p _ h l⟩
  rintro ⟨v,_,d,k⟩ w _ a
  exact d.unique a ▸ k

#print axioms body_delta
#print axioms body_local
end GapStudy.ThreeSort.Local.Obj.Clock
