import PanelPlan.Spine

namespace GapStudy.Chart
open IBLP IBLP.Shift IBLP.WF030
noncomputable section
variable {X Y Z : Diagram} {k : Block} {a b c h m n i j u v x y z L : ℕ} {F J : ℕ → ℕ}


open IBLP.Shift.TR

theorem Deck.eqRows (d : Deck X n h m F) (w : ∀ i, i≤m → atRow Y n i=atRow X n i) :
    Deck Y n h m F := by
  refine ⟨?_,by rw [w _ (Nat.zero_le _),d.two],?_,?_,?_,?_,?_,?_,?_⟩
  · intro i l;rw [w i l];exact d.form i l
  · intro i l;rw [w i l];exact d.first i l
  · intro i l;rw [w i l];exact d.pivot i l
  · intro i l;rw [w i l];exact d.center i l
  · intro i l;rw [w i l];exact d.head i l
  · intro i l;rw [w _ l];exact d.parent i l
  · intro i l;rw [w i l];exact d.marks i l
  intro i l;rw [w i l];exact d.cells i l

theorem Deck.restrict (d : Deck X n h m F) (y : Y <+: X) (l : n+m≤Y.length) (p : 0<n) :
    Deck Y n h m F :=
  d.eqRows fun _ i => (lineInitial y (by omega) (by omega)).symm

theorem Deck.extend (d : Deck X n h m F) (y : X <+: Y) (l : n+m≤X.length) (p : 0<n) :
    Deck Y n h m F :=
  d.eqRows fun _ i => lineInitial y (by omega) (by omega)

theorem layer_size (n) : (layers n).length=slot n+n := by
  have y := layers_len n
  rw [slot] at y;omega

theorem seed_deck (l : i≤m+1) : Deck (seed m) (slot i) (spineAt (i+2)) i spineAt :=
  (deck_layers i).extend (Station.Seed.earlier l) (layer_size i).ge
    (by have := slot_low i;omega)

theorem layer_prefix (m : ℕ) : layers m <+: (seed m).dropLast := by
  have y := Station.Seed.earlier (m:=m) (i:=m) (by omega)
  have t : (layers m).length≤(seed m).length-1 := by
    rw [Station.Seed.seed_end,layer_size];have := slot_mono m;omega
  rw [List.dropLast_eq_take]
  rw [List.prefix_iff_eq_take,List.take_take,Nat.min_eq_left t]
  exact List.prefix_iff_eq_take.mp y

#print axioms seed_deck

end
end GapStudy.Chart

