import PanelA.Genuine

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Classification of the entire marked part of an output. Even a
numerically nonstandard trial cannot contain additional active points. -/
open scoped Classical
variable {A : World} {s k t u v i j x : A.N}

theorem Stem.nextPoint (A : World) :
    ∀ s i, Stem A s → Moves.on A s i → i<tip A s → ∃ j, edge A s i j := by
  apply Arith.transfer (P:=fun A =>
    ∀ s i, Stem A s → on A s i → i<tip A s → ∃ j, edge A s i j)
  · route_form
  intro s i h a l
  have p : ∃ j : ℕ, on genuine s j ∧ Nat.lt i j := ⟨_,h.top,(lt_std ..).mp l⟩
  obtain ⟨m,b⟩ := Nat.find_spec p
  have d := h.parent _ m ((lt_std ..).mpr (Nat.zero_lt_of_lt b))
  have y := h.tight _ _ i d a ((lt_std ..).mpr b)
  have z : q genuine s (Nat.find p) ≤ i := by
    by_contra u
    exact Nat.find_min p ((lt_std ..).mp d.2.2.1) ⟨d.1,Nat.lt_of_not_ge u⟩
  exact ⟨_,a,m,(lt_std ..).mpr b,Nat.le_antisymm z ((le_std ..).mp y)⟩

theorem latest (A : World) : ∀ s k x, Stem A s → Gate A k s → φ A k (P A k)≤x →
    ∃ i, on A s i ∧ P A k ≤ i ∧ φ A k i≤x ∧
      ∀ j, on A s j → i<j → x<φ A k j := by
  apply Arith.transfer (P:=fun A => ∀ s k x, Stem A s → Gate A k s → φ A k (P A k)≤x →
    ∃ i, on A s i ∧ P A k ≤ i ∧ φ A k i≤x ∧
      ∀ j, on A s j → i<j → x<φ A k j)
  · route_form
  intro s k x d a l
  let R := fun i : ℕ => on genuine s i ∧ φ genuine k i ≤ x
  have z : R (P genuine k) := ⟨a.cut,(le_std ..).mp l⟩
  have t := (le_std ..).mp (d.max _ a.cut)
  obtain ⟨u,v⟩ := Nat.findGreatest_spec t z
  refine ⟨_,u,(le_std ..).mpr (Nat.le_findGreatest t z),(le_std ..).mpr v,?_⟩
  intro i r w
  refine (lt_std ..).mpr (Nat.lt_of_not_ge fun b => ?_)
  exact Nat.findGreatest_is_greatest ((lt_std ..).mp w) ((le_std ..).mp (d.max i r)) ⟨r,b⟩

theorem Reply.locate (d : Reply A s k t) (b : φ A k (P A k)≤x) (m : on A t x) :
    ∃ i j, on A s i ∧ P A k ≤ i ∧ j≤width A k s t i ∧ x=φ A k i+j := by
  have u := d.src.1.stem
  have z := d.out.1.stem
  obtain ⟨i,a,r,c,g⟩ := latest A s k x u d.gate b
  have cap : x≤φ A k i+width A k s t i := by
    rcases (u.max i a).eq_or_lt with e|e
    · rw [e,←d.track.tip];exact z.max x m
    obtain ⟨j,f⟩ := Stem.nextPoint _ _ _ u a e
    have y := g _ f.2.1 f.2.2.1
    have v := z.parent _ (d.track.icon f.2.1).marked ((zero_bound _ _).trans_lt y)
    have l := z.tight _ _ _ v m y
    rwa [d.track.attachTo _ _ f r] at l
  obtain ⟨j,h⟩ := add_extra A _ _ c
  exact ⟨i,j,a,r,(reflect_order A _ _ _ (h.symm.trans_le cap)),h⟩

theorem Reply.high_on (a : Reply A s k t) (b : Reply A s k v)
    (l : φ A k (P A k)≤x) (h : on A t x) : on A v x := by
  obtain ⟨i,j,p,q,r,rfl⟩ := a.locate l h
  rw [widths (a.track.raw_eq b.track)] at r
  exact b.track.present p q r

#print axioms Reply.locate

end
end GapStudy.ThreeSort.Local.Arith.Moves
