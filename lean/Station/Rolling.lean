import Station.SeamFinish

/-! Horizontal repetition, with the final cell also permitted as
a control for obtaining the initial supply. The auxiliary station
can be the source in this latter case. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Band (Face)
variable {m s t c i j n u v w x y d a b : ℕ} {B E L : Book} {k : Block} {f F : Fn} {X : Diagram}

theorem Drift.same (m : ℕ) (B : Book) (v n : ℕ) : Drift m B B v v n id where
  earlier := fun _ _ => rfl
  levels := le_rfl
  first := fun _ => rfl
  direct := by
    intro s u i j f p _ _
    refine ⟨?_,fun _ => p.edge⟩
    rintro rfl
    exact p.edge.jump

theorem Drift.extend (h : Drift m B E u v n F) (r : Front E L v x)
    (l : ∀ i t, t≤m+1 → cell m i t ≤ n → cell m (F i) t ≤ x) :
    Drift m B L u v n F := by
  refine ⟨fun _ a => (h.earlier _ a).trans (r.old _ (a.trans_le h.levels)),h.levels,h.first,?_⟩
  intro t w i j f p e _
  have b := h.move p.edge e
  have c := r.low (l j _ p.wire.grade e)
  exact ⟨fun u => (b.1 u).move c,fun u => (b.2 u).move c⟩

theorem push_zero (c : ℕ) : push c 0=id := by
  funext x;unfold push;split <;> rfl

theorem cell_order (p : t≤m+1) (l : s≤m+1) :
    cell m i t<cell m j s ↔ i<j ∨ i=j ∧ t<s := by
  rcases lt_trichotomy i j with e|rfl|e
  · exact iff_of_true (increasing_cells e p) (.inl e)
  · rw [cell,cell];omega
  exact iff_of_false (increasing_cells e l).not_gt (by omega)

def repeats (c j b : ℕ) := push c (b*(j-c))

theorem repeats_at (e : c≤x) : repeats c j b x=x+b*(j-c) := push_ge e
theorem repeats_low (e : x<c) : repeats c j b x=x := push_lt e

theorem repeats_next (e : c≤j) : repeats c j (b+1) c=repeats c j b j := by
  rw [repeats_at le_rfl,repeats_at e,Nat.add_mul,Nat.one_mul];omega

theorem repeats_mono (e : a≤b) : repeats c j a x ≤ repeats c j b x := by
  rcases lt_or_ge x c with p|p
  · rw [repeats_low p,repeats_low p]
  rw [repeats_at p,repeats_at p]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _

theorem repeats_le (c j b x : ℕ) : x≤repeats c j b x := (push_strict _ _).id_le _

theorem repeats_strict (c j b : ℕ) : StrictMono (repeats c j b) := push_strict _ _

theorem repeats_zero (c j : ℕ) : repeats c j 0=id := by rw [repeats,Nat.zero_mul,push_zero]

def floorAt (m j s : ℕ) := wall m j+s
theorem floor_succ (m j s : ℕ) : floorAt m j s+1=cell m j s := by unfold floorAt cell;omega
theorem floor_one (m j : ℕ) : floorAt m j (m+1)=top m j := by unfold floorAt top cell;omega

structure Rolling (m : ℕ) (B : Book) (u c j s : ℕ) (X : Diagram) : Prop where
  valid : Path D X
  path : Trail m B X u (floorAt m j s)
  wide : c<j
  limit : s≤m+1
  allow : 0<c ∨ u=0 ∧ s=m+1
  active : Face (IBLP.active X) (fun x => (B u).atN (wall m c+x))
    (fun x => (B u).atN (wall m j+x)) (1+s)
  far : (B u).atN (floorAt m j s)<X.length
  low : ∀ t, t<s → Horiz m B t u c j

namespace Rolling
variable (p : Rolling m B u c j s X)
include p

theorem covered : cell m c s ≤ floorAt m j s := by
  have d := increasing_cells (y:=s) p.wide p.limit
  rw [←floor_succ m j] at d
  exact Nat.le_of_lt_succ d

theorem cut : (IBLP.active X).pivot=(B u).atN (cell m c s) :=
  p.active.pivot.trans (congrArg _ (cell_plus ..))
theorem start : (IBLP.active X).minPt=(B u).atN (wall m c) := p.active.left
theorem pos : 0<(IBLP.active X).pivot := by
  rw [p.cut]
  exact p.path.track.pos ((by decide : 0<2).trans (cell_pos ..)) p.covered

theorem stage (b : ℕ) : AtBlock ⟨X,b⟩ := AtBlock.all p.valid p.pos b

theorem source (b : ℕ) : Surface m B u c s (floorAt m j s) ⟨X,b⟩ := by
  refine ⟨p.stage b,p.path,p.cut,p.limit,p.covered,p.far,?_,p.allow⟩
  intro v t x l
  exact (p.path.old_lt t l).trans_le ((p.path.track.le (Nat.zero_le _)
    ((wall_lt ..).le.trans p.covered)).trans_eq p.start.symm)

theorem rung (b : ℕ) (h : x<1+s) :
    (Block.mk X b).φ ((B u).atN (wall m c+x)) =
    (Block.mk X b).prev ((B u).atN (wall m j+x)) := by
  have w := p.active.cell x h
  have d := p.stage b
  have l := w.below d.ctrl
  have e : (IBLP.active X).minPt ≤ (B u).atN (wall m c+x) :=
    p.start.trans_le (p.path.track.le (Nat.le_add_right _ _)
      ((by unfold cell;omega : wall m c+x ≤ cell m c s).trans p.covered))
  have z : (B u).atN (wall m c+x) ∈ (IBLP.active X).pts := by
    obtain ⟨i,l,e,_⟩ := w
    rw [←e]
    exact Line.idxMem _ ((Nat.lt_of_succ_lt l).trans d.ctrl.within)
  exact (d.middle e l z).trans (congrArg _ (w.mate d.ctrl))

end Rolling
end GapStudy.Station
