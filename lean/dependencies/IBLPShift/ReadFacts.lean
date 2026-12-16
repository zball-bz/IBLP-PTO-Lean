import IBLPShift.Rewind

/-! Composition by a unit operation, keeping track of the exact marks
needed for the next operation. -/
namespace IBLP.Shift
open WF030
variable {X Y : Diagram} {r C s t : Line} {i j a b c x y z m v : Nat}

theorem pair_of (d : Source r m) (l : r.count=1) : r=two r.minPt m := by
  have u := d.kind.2 l
  have v := d.sh.sum
  have e : r.pts.length=2 := by omega
  apply line_ext u _ (d.nostar (by omega))
  change r.pts=[r.minPt,m]
  have q := d.sh.final
  rw [e] at q
  have h := d.sh.last
  cases f : r.pts with
  | nil => rw [f] at e;contradiction
  | cons t v =>
    unfold Line.minPt Line.atN
    rw [f] at e h ⊢
    cases v with
    | nil => simp at e
    | cons b w =>
      have : w=[] := by have : w.length=0 := by simpa using e
                        exact List.eq_nil_of_length_eq_zero this
      subst w
      simp at h;rw [h];rfl

theorem triple_of (d : Shape r m) (c : r.count=2) (u : r.period=1) (k : r.marks=[]) :
    r=three r.minPt r.father m := by
  have l := d.sum
  have e : r.pts.length=3 := by omega
  apply line_ext u _ k
  change r.pts=[r.minPt,r.father,m]
  apply List.ext_getElem?
  intro i
  match i with
  | 0 =>
    rw [List.getElem?_eq_getElem (by omega),Line.minPt,r.idx (by omega)];rfl
  | 1 =>
    rw [Line.father,e,List.getElem?_eq_getElem (by omega),r.idx (by omega)];rfl
  | 2 =>
    have v := d.last
    rw [List.getLast?_eq_getElem?,e] at v;exact v
  | i+3 => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp)]

namespace Rewind
variable (d : Rewind X C s)
include d

theorem pair (c : (line X C.pivot).count=1) : s=two (move X C (line X C.pivot).minPt) (X.length+1) := by
  rw [←d.min];exact pair_of d.out.source (d.count.trans c)

theorem triple (c : (line X C.pivot).count=2) (l : (line X C.pivot).period=1) :
    s=three (move X C (line X C.pivot).minPt) (move X C (line X C.pivot).father) (X.length+1) := by
  have m := d.count.trans c
  have e : s.period=1 := by rw [d.small l,d.mapped.per,l]
  rw [←d.min,←d.father]
  exact triple_of d.out.form m e (d.out.source.nostar (by omega))

theorem fixed_center (p : 1<(line X C.pivot).period) (lo : (line X C.pivot).center<C.minPt) :
    s.center=(line X C.pivot).center := by
  have sh := d.src.sh
  have z := (d.valid.clean.initial d.valid.sound.rows (List.prefix_append X [C])
    C.pivot d.pos d.valid.bound).2.2 p
  have y := (d.mapped.center sh).trans (move_low _ lo)
  have u := (d.mapped.pivot sh).trans (move_low X (Nat.lt_trans sh.pivotCenter lo))
  rw [d.first,noGap (by rw [u,y];exact z),nativeEmpty,y]

theorem ceases (l : (line X C.pivot).count+1=(line X C.pivot).period)
    (e : (line X C.pivot).center<C.minPt) :
    s.center=(line X C.pivot).center :=
  d.fixed_center (by have:=d.src.sh.posCount;omega) e

theorem kept (m : b∈(line X C.pivot).marks)
    (ok : survives (X++[C]) C (line X C.pivot) b=true) :
    move X C b∈s.marks := by
  rw [d.first,nativeMarks _ _ (Nat.zero_le _),List.range'_zero,List.append_nil]
  apply (markPerm _ _ _).symm.subset
  apply List.mem_append_left
  rw [transfer,List.length_append,List.length_singleton]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨m,ok⟩)

theorem carries (m : b∈(line X C.pivot).marks)
    (test : b<C.minPt ∨
      ((line X C.pivot).afterPaired b<C.minPt ∧ move X C b∈C.marks)) :
    move X C b∈s.marks := by
  apply d.kept m
  have u := (d.src.window b m).data d.src.sh
  obtain ⟨_,lt,_,_,f,g,_⟩ := u
  have bx := d.valid.sound.prefix (List.prefix_append X [C])
  obtain ⟨t,r,_⟩ := (bx.indexed _ d.pos d.valid.bound).exact b m
  have := r.ends
  have e : firstLow (X++[C]) ((line X C.pivot).paired b) b b=some b :=
    (Meet.base (X:=X++[C]) (by rw [lastLine];exact lt)).first (by omega) (Nat.le_refl _)
  rw [firstLow] at e
  rw [lastLine] at e
  rw [survives,trace,e]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem]
  rcases test with l|⟨l,h⟩
  · exact .inl l
  right
  rw [List.length_append,List.length_singleton]
  exact ⟨by rw [Line.ap,if_pos l];omega,h⟩

theorem forward (w : Cell (line X C.pivot) x y b)
    (q : x<C.minPt) (f : y<C.minPt) :
    Cell s x y (move X C b) := by
  have t := d.cell w
  rw [move_low _ q,move_low _ f] at t
  exact t

end Rewind

def twinned (X : Diagram) (C : Line) (v : Nat) :=
  Reads X C (two v (X.length+1))

namespace OK
variable (h : OK X C)
include h
theorem copy_from (p : 0<v) (t : twinned X C v) : ∃ s,
    Reads X C s ∧ Rewind X (two v (X.length+1)) s := by
  obtain ⟨s,d⟩ := (h.read t).rewind p
  exact ⟨s,Path.trans t d.reads,d⟩
end OK
end IBLP.Shift
