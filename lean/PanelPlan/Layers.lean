import PanelPlan.Long

namespace GapStudy.Chart
open IBLP IBLP.Shift Encodable ThreeSort.Local Arith Arith.Moves
noncomputable section
variable {X Y Z : Diagram} {k : IBLP.WF030.Block} {a b c h m n i j u v x y z L s t r : ℕ} {F J : ℕ → ℕ}
local notation "A" => genuine


open IBLP.Shift.TR
open Station.Seed

theorem proper_seed (m : ℕ) : proper (seed m) := ⟨m+2,Path.here _⟩
theorem proper_layers (m : ℕ) : proper (layers m) :=
  (proper_seed m).prefix (earlier (Nat.le_succ _))

theorem built_layers (l : m≤j) : Built j (layers m) spineAt (m+3) := by
  induction m with
  | zero =>
    refine (built_four j).close (Nat.zero_le j) (proper_layers _) (List.prefix_append _ _)
      rfl (deck_layers 0) rfl
  | succ m ih =>
    have e := layers_len m
    refine (ih (by omega)).close l (proper_layers _) (inc (by omega)) ?_ ?_ ?_
    · rw [layer_size (m+1),←e];omega
    · rw [e];exact deck_layers _
    rw [e,spine_slot]

theorem initial (j : ℕ) :
    Built j (seed j).dropLast (Station.Seed.right j) (j+1) := by
  have x := built_layers (j:=j) le_rfl
  have p := (proper_seed j).prefix (List.dropLast_prefix _)
  have y : (seed j).dropLast.length=(layers j).length+(j+1) := by
    rw [List.length_dropLast,seed_end,←layers_len];omega
  have b : Deck (seed j).dropLast ((layers j).length+1) (spineAt (j+3)) j spineAt := by
    rw [layers_len]
    exact ((seed_deck (m:=j) le_rfl).shorter (i:=j) (by omega)).restrict
      (List.dropLast_prefix _) (by rw [y,←layers_len];omega) (by have := slot_low (j+1);omega)
  apply (x.opening le_rfl p (layer_prefix j) y b).rename
  rintro (_|i) _
  · exact spine_slot j
  rw [opposite,layers_len];rfl

#print axioms initial

end
end GapStudy.Chart
