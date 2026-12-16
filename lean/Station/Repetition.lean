import Station.RollStep

/-! Any finite number of groups in one actual expansion. The
addresses are the family bases in the full scan. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {m s t c i j n u v w x y d a b : ℕ} {B E L : Book} {k : Block} {f F : Fn} {X : Diagram}

theorem repeats_limit (l : c≤j) (m s b : ℕ) :
    floorAt m (repeats c j b j) s = floorAt m j s+reach m (b*(j-c)) := by
  rw [repeats_at l,floorAt,floorAt,wall_shift];omega

theorem rolled_slot (e : a≤b) (l : t≤m+1) (d : s≤m+1) (w : cell m i t≤floorAt m j s) :
    cell m (repeats c j a i) t ≤ floorAt m (repeats c j b j) s := by
  have h : cell m i t < cell m j s := by rw [←floor_succ m j s];exact Nat.lt_succ_of_le w
  rw [cell_order l d] at h
  have v : cell m (repeats c j a i) t < cell m (repeats c j b j) s := by
    rcases h with h|⟨rfl,z⟩
    · exact increasing_cells (((repeats_strict _ _ _) h).trans_le (repeats_mono e)) l
    exact (cell_mono (repeats_mono e) le_rfl).trans_lt (by unfold cell;omega)
  rw [←floor_succ m _ s] at v
  exact Nat.le_of_lt_succ v

theorem RunState.next (p : RunState m B E u c j s X b) (r : Rolling m B u c j s X) :
    ∃ L, RunState m B L u c j s X (b+1) := by
  have h := p.seam r
  have z := h.front
  rw [repeats_next r.wide.le] at z
  change Front E _ u (floorAt m (repeats c j b j) s) at z
  have t := repeats_limit r.wide.le m s (b+1)
  refine ⟨_,?_,p.early.trans (z.low (floor_mono (repeats_le ..))),?_,?_⟩
  · rw [t]
    exact h.trail (t ▸ r.path.long.trans (floor_mono (repeats_le c j (b+1) j)))
  · intro i l
    rcases l.eq_or_lt with rfl|l
    · exact h.drift
    exact (p.moved i (Nat.le_of_lt_succ l)).extend z (fun _ _ l' e =>
      rolled_slot (Nat.le_of_lt_succ l) l' r.limit e)
  exact fun _ _ => h.send _

namespace Rolling
variable (r : Rolling m B u c j s X)
include r

theorem repeat_all (b : ℕ) : ∃ E, RunState m B E u c j s X b := by
  induction b with
  | zero => exact ⟨B,r.starting⟩
  | succ b ih =>
    obtain ⟨E,t⟩ := ih
    exact t.next r

theorem strict (b : ℕ) : IBLP.Shift.R (expand X b) < IBLP.Shift.R X := by
  have s := sound030.ofPath r.valid
  have p := r.pos
  have n : X≠[] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt r.far)
  cases b
  · rw [expand_zero]
    exact step_lt s ⟨n,0,rfl⟩
  rw [←expand_op p]
  exact step_lt s ⟨n,_,rfl⟩

theorem retained (b : ℕ) {x : ℕ} (l : x<X.length) : SameRows X (expand X b) x := by
  have e : x≤X.dropLast.length := by rw [List.length_dropLast];omega
  have q := (SameRows.of_prefix (List.dropLast_prefix X) e).symm
  cases b
  · rwa [expand_zero]
  exact q.trans (SameRows.of_prefix (r.stage _).retained e)

end Rolling
#print axioms Rolling.repeat_all
end GapStudy.Station
