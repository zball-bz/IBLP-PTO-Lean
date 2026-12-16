import PanelPlan.Copy

namespace GapStudy.Chart
open IBLP IBLP.Shift IBLP.WF030
noncomputable section
variable {X Y Z : Diagram} {k : Block} {a b c h m n i j u v x y z L : ℕ} {F J : ℕ → ℕ}


/-! Literal rows at each step of the initial expansion. -/
open IBLP.Shift.TR
open Station.Seed

def spineAt (i : ℕ) := spine (2+i)
theorem spine_slot (i : ℕ) : spineAt (i+3)=slot i := by
  rw [spineAt,show 2+(i+3)=i+5 by omega];rfl

def opposite (h n : ℕ) : ℕ → ℕ
  | 0 => h
  | i+1 => n+i

theorem deck_given
    (p : ∀ i, i≤m → Complex (atRow X n i) (n+i))
    (sz : ∀ i, i≤m → (atRow X n i).count=i+2)
    (q : ∀ i, i≤m → ∀ l, l ≤ i+2 → (atRow X n i).atN l=F l)
    (z : ∀ i, i≤m → ∀ l, l ≤ i+1 → (atRow X n i).dst l=opposite h n l)
    (t : ∀ i, i≤m → (atRow X n i).marks=List.range' n i) : Deck X n h m F := by
  refine ⟨p,sz _ (Nat.zero_le _),fun i l => q _ l 0 (Nat.zero_le _),?_,?_,
    fun i l => z _ l 0 (Nat.zero_le _),?_,t,?_⟩
  · intro i l
    rw [Line.pivot,sz _ l]
    exact q _ l _ (by omega)
  · intro i l
    rw [Line.center,sz _ l]
    exact q _ l _ le_rfl
  · intro i l
    have a := p _ l
    rw [←a.dstFather a.size,sz _ l]
    exact z _ l _ (by omega)
  intro i l x y b
  rw [Cell,sz _ l]
  constructor
  · rintro ⟨j,r,u,v,w⟩
    rw [q _ l _ (by omega)] at u v
    rw [z _ l _ (by omega)] at w
    cases j with
    | zero => exact .inl ⟨u.symm,v.symm,w.symm⟩
    | succ j => exact .inr ⟨j,by omega,u.symm,v.symm,w.symm⟩
  rintro (⟨rfl,rfl,rfl⟩|⟨j,r,rfl,rfl,rfl⟩)
  · exact ⟨0,by omega,q _ l _ (by omega),q _ l _ (by omega),z _ l _ (by omega)⟩
  exact ⟨j+1,by omega,q _ l _ (by omega),q _ l _ (by omega),z _ l _ (by omega)⟩

theorem deck_zero : Deck (layers 0) (slot 0) (spineAt 2) 0 spineAt := by
  have q : atRow (layers 0) (slot 0) 0=quad 2 3 4 5 := rfl
  refine deck_given ?_ ?_ ?_ ?_ ?_ <;> intro i l <;> obtain rfl := Nat.eq_zero_of_le_zero l
  · rw [q];exact quad.form (by decide) (by decide) (by decide)
  · rfl
  · intro j h
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> rfl
  · intro j h
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rfl
  rfl

theorem deck_layers (m : ℕ) : Deck (layers m) (slot m) (spineAt (m+2)) m spineAt := by
  cases m with
  | zero => exact deck_zero
  | succ m =>
    rw [←seed_eq,show m.succ+2=m+3 by omega,spine_slot]
    have e (i) (l : i≤m+1) : atRow (seed m) (slot (m+1)) i=lineAt m i := generated l
    refine deck_given ?_ ?_ ?_ ?_ ?_ <;> intro i l <;> rw [e _ l]
    · exact (data m).rowForm (by rw [trail_len];exact l)
    · exact count l
    · exact fun _ t => front l t
    · intro j a
      rw [dest l a]
      cases j <;> rfl
    have p := nativeMarks (shape m) (slot (m+1)) (T:=trail m) (i:=i) (by rw [trail_len];exact l)
    exact p

#print axioms deck_layers

end
end GapStudy.Chart
