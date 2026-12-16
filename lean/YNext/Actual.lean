import YNext.NativeRules
import YNext.Initialized

/-! Instantiate the physical block simulation on a computed 1-Y
bad root. The two branches differ in the mountain above/below the
active level; both preserve the same finite upper capacity. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

namespace Actual
open OneY.Numeric (RootedRow BadAt rows layers active_parent_lower_root
  badAtTerminalContext badAt_height_and_top expandedMountain
  findBadRoot findBadRoot_sound expandValues)
variable {a : RootedRow} {h c : ℕ}


theorem lower_root (a : RootedRow)
    (e : ((level a 1).row t).parent j=some i) :
    (level a 0).rootAt ((level a 0).height i) j=i ∧ (level a 0).height i<(level a 0).height j :=
  (active_parent_lower_root a (K:=1) (d:=t) e (by decide : 0<1)).symm

def bottom (bad : BadAt a 0 t x c) (cap : ℕ) : Plan where
  L := level a 0
  U := level a 1
  Q := (badAtTerminalContext a bad).coordinates
  upper := false
  slot := t
  cap := cap
  lowPay _ := bad.1
  topPay := by intro e;contradiction
  room := by intro e;contradiction
  nested := fun e => lower_root a e

def top (bad : BadAt a 1 t x c) (l : t<h) : Plan where
  L := level a 0
  U := level a 1
  Q := (badAtTerminalContext a bad).coordinates
  upper := true
  slot := t
  cap := h
  lowPay := by intro e;contradiction
  topPay _ := bad.1
  room _ := l
  nested := fun e => lower_root a e

def template (bad : BadAt a n t x c) : Profile :=
  ⟨(expandedMountain a bad 0).height,fun i => ((expandedMountain a bad 0).row i).parent,
    fun i => ((expandedMountain a bad 1).row i).parent⟩

theorem bottom_rules (bad : BadAt a 0 t x c) (h : ℕ) :
    (bottom bad h).Rules (template bad) :=
  (bottom bad h).ground_rules rfl (badAtTerminalContext a bad).last_height

theorem top_rules (bad : BadAt a 1 t x c) (l : t<h) :
    (top bad l).Rules (template bad) :=
  (top bad l).upper_rules rfl (badAtTerminalContext a bad).last_height

variable {s : ZeroY.Expr}

theorem run (bad : BadAt (word s) n t x c) (q : n<2) (len : s.values.length=x+1)
    (cap : Capped h s) (a : Full X (ofWord s) F h (x+1))
    (p : Path D X) (m : ℕ) :
    (∀ j, (expandedMountain (word s) bad 1).height j≤h) ∧
    ∃ Y G, Path D Y ∧ Full Y (template bad) G h (x+m*(x-c)) ∧ Descent Y X := by
  have b : ∀ i, i<x → (level (word s) 1).height i≤h :=
    fun i l => cap i (by omega)
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · constructor
    · intro j
      let C := (bottom bad h).ordinary
      exact b (C.source0 j) (C.source0_bounds j)
    exact Plan.process (p:=bottom bad h) a p (bottom_rules bad h) m
  have d : t<h := ((level (word s) 1).parent_source (p:=c) (c:=x) bad.1).trans_le
    (cap x (by omega))
  exact ⟨Chart.cap (badAtTerminalContext _ bad) b,
    Plan.process (p:=top bad d) a p (top_rules bad d) m⟩

theorem agree (m : ℕ)
    (e : findBadRoot s.values s.legal (s.values.length-1)=some ⟨n,t,c⟩) :
    Agrees (template (findBadRoot_sound _ _ _ e).2) (ofWord (Numeric.expand s m))
      (Numeric.expand s m).values.length :=
  ⟨fun _ l => (Numeric.expandValues_height_of_badRoot _ _ _ e 0 l).symm,
    fun _ l q => (Numeric.expandValues_parent_of_badRoot _ _ _ e 0 q l).symm,
    fun _ l q => (Numeric.expandValues_parent_of_badRoot _ _ _ e 1 q l).symm⟩

theorem live (m : ℕ) (len : s.values.length=x+1)
    (e : findBadRoot s.values s.legal (s.values.length-1)=some ⟨n,t,c⟩) (q : n<2)
    (cap : Capped h s) (a : Full X (ofWord s) F h (x+1)) (p : Path D X) :
    Capped h (Numeric.expand s m) ∧
    ∃ Y G, Path D Y ∧ Full Y (ofWord (Numeric.expand s m)) G h (Numeric.expand s m).values.length ∧
      Descent Y X := by
  have w := (findBadRoot_sound _ _ _ e).2
  have xx : x=s.values.length-1 := by omega
  rw [xx] at len a
  obtain ⟨limit,Y,G,b,v,z⟩ := run (s:=s) w q len cap a p m
  have size : (Numeric.expand s m).values.length=
      s.values.length-1+m*(s.values.length-1-c) := by
    change (expandValues _ _ m).length=_
    rw [Numeric.expandValues_of_badRoot _ _ _ e,Numeric.reconstructedValues_length]
  rw [←size] at v
  refine ⟨?_,Y,G,b,v.relabel (agree m e) ?_,z⟩
  · intro i l
    exact (Numeric.expandValues_height_of_badRoot _ _ m e 1 l).trans_le (limit i)
  intro i j q _ h
  exact ((expandedMountain (word s) w 1).row q).parent_left h

#print axioms run
#print axioms live
end Actual
end YNext.Band
