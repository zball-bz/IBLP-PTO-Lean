import ZThree.DoubleBody

/-! The restricted readings are invariant under any sort-preserving
isomorphism carrying each specified family region onto its copy. -/
namespace GapStudy.ThreeSort.Double
open Function
variable {M : Model} {k : Kind} {p q : Front} {ρ η : Env M} {r n m : ℕ}
variable {L : Model} (u : Iso M L)
    {P Q : M.F → Prop} {P' Q' : L.F → Prop}

theorem iso_fixed (e : ∀ x, P' (u.f x) ↔ P x) :
    fixed P' (u.env ρ) n ↔ fixed P ρ n :=
  forall_congr' fun _ => imp_congr_right fun _ => e _

theorem iso_read (e : ∀ x, P' (u.f x) ↔ P x) (ρ : Env M) (p : Front) :
    read P' (u.env ρ) p ↔ read P ρ p := by
  induction p generalizing ρ with
  | leaf => exact u.low_eval _ _
  | bind b p ih =>
    cases b with
    | true =>
      rw [read,read,←u.f.forall_congr_right]
      exact forall_congr' fun x => imp_congr (e x) (by rw [←u.env_top,ih])
    | false =>
      rw [read,read,←u.f.exists_congr_right]
      exact exists_congr fun x => and_congr (e x) (by rw [←u.env_top,ih])

theorem iso_room (e : ∀ x, Q' (u.f x) ↔ Q x) (k : Kind) (x : M.Out k) :
    room L Q' k (u.out k x) ↔ room M Q k x := by
  cases k with
  | num => rfl
  | real => exact e _

theorem iso_finds (e : ∀ x, P' (u.f x) ↔ P x) (b : ∀ x, Q' (u.f x) ↔ Q x)
    (ρ : Env M) (k : Kind) (p : Front) :
    finds P' Q' (u.env ρ) k p ↔ finds P Q ρ k p := by
  unfold finds
  rw [←(u.out k).exists_congr_right]
  refine exists_congr fun y => and_congr (iso_room u b k _) ?_
  rw [←(u.val k).forall_congr_right]
  exact forall_congr' fun x => iff_congr (u.tag_mem _ _ _) (by rw [←u.env_bind,iso_read u e])

theorem iso_decides (e : ∀ x, P' (u.f x) ↔ P x) (ρ : Env M) (k : Kind) (p q : Front) :
    decides P' (u.env ρ) k p q ↔ decides P ρ k p q := by
  unfold decides
  rw [←(u.val k).forall_congr_right]
  exact forall_congr' fun x => by rw [←u.env_bind,iso_read u e,iso_read u e]

include u in
theorem iso_delta (r : ℕ) : DeltaCA L r ↔ DeltaCA M r := by
  have e (x) : whole L (u.f x) ↔ whole M x := Iff.rfl
  constructor
  · intro v k p q h t ρ d
    exact (iso_finds u e e ρ k p).mp (v _ _ _ h t _ ((iso_decides u e _ _ _ _).mpr d))
  intro v k p q h t η d
  obtain ⟨ρ,rfl⟩ := u.env_onto η
  exact (iso_finds u e e ρ k p).mpr (v _ _ _ h t _ ((iso_decides u e _ _ _ _).mp d))

#print axioms iso_delta
end GapStudy.ThreeSort.Double
