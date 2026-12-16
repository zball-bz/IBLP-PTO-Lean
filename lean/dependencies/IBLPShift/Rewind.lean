import IBLPShift.Run

/-! The exact initial row read by [1].  All references to rows preceding
the active row are in X, so changes of the final row can be chained. -/
namespace IBLP.Shift
open WF030
variable {X Y : Diagram} {r C s t : Line} {i j a b c x y z : Nat}

def OK (X : Diagram) (C : Line) := Path IBLP.D (X++[C])
abbrev Reads (X : Diagram) (C s : Line) := Path (X++[C]) (X++[s])
def move (X : Diagram) (C : Line) := C.ap (X.length+1)

theorem move_low (X : Diagram) (l : x<C.minPt) : move X C x=x := if_pos l
theorem move_pair (X : Diagram) (a b : Nat) (l : x<a) : move X (two a b) x=x :=
  move_low _ l

def takeRow (X : Diagram) (C : Line) :=
  markCompletion X (List.replicate X.length [])
    (transfer (X++[C]) C (line X C.pivot))

structure Rewind (X : Diagram) (C s : Line) : Prop where
  valid : OK X C
  pos : 0<C.pivot
  act : op (X++[C]) 1=X++[s]
  first : s=native (X.length+1) (takeRow X C) (gap X (takeRow X C)) 0

namespace OK
variable (h : OK X C)
include h
theorem sound : Sound (X++[C]) := sound030.ofPath h
theorem clean : Clean (X++[C]) := Shift.clean h
theorem read (z : Reads X C s) : OK X s := Path.trans h z

theorem index : Checked (X++[C]) C := by
  have a := h.sound.indexed _ (by simp : 0<(X++[C]).length) (Nat.le_refl _)
  rw [activeLine,lastLine] at a;exact a

theorem form : Shape C (X.length+1) := by
  have e := h.sound.rows.top (by simp)
  rw [lastLine,List.length_append,List.length_singleton] at e
  exact e

theorem source : Source C (X.length+1) := by
  have k := (h.clean _ (by simp : 0<(X++[C]).length) (Nat.le_refl _)).1
  rw [activeLine,lastLine] at k
  exact ⟨h.form,h.index.window,k⟩

theorem bound : C.pivot≤X.length := Nat.le_of_lt_succ h.form.pivotLt
theorem top : move X C C.pivot=X.length+1 := h.form.apTop (Nat.le_of_lt h.form.pivotLt)
theorem active_point (w : Cell C x y z) : move X C x=z := w.mate h.form
theorem origin (p : 0<C.pivot) : Source (line X C.pivot) C.pivot := by
  have g := h.bound
  have s := h.sound.prefix (List.prefix_append X [C])
  have m := h.clean.initial h.sound.rows (List.prefix_append X [C])
  exact ⟨s.rows _ p g,(s.indexed _ p g).window,(m _ p g).1⟩

theorem avail (p : 0<C.pivot) : Ready (X++[C]) := h.sound.ready (by rw [lastLine];exact p)
theorem moved (p : 0<C.pivot) : Shape (transfer (X++[C]) C (line X C.pivot)) (X.length+1) := by
  have z := (h.avail p).shaped h.sound.rows
  rw [replacement,rootLine,lastLine,lineInitial (List.prefix_append X [C]) h.bound p,
    List.length_append,List.length_singleton] at z
  exact z

theorem data (p : 0<C.pivot) :
    Mapped (move X C) (line X C.pivot) (takeRow X C) ∧
    Shape (takeRow X C) (X.length+1) := by
  obtain ⟨e,u,_,s⟩ := blank (h.moved p) X X.length
  exact ⟨⟨e.trans (by rw [transfer,List.length_append,List.length_singleton]; rfl),u⟩,s⟩

theorem rewind (p : 0<C.pivot) : ∃ s, Rewind X C s := by
  let r := takeRow X C
  let T := gap X r
  let F := family (X.length+1) r T
  refine ⟨native (X.length+1) r T 0,h,p,?_,rfl⟩
  obtain ⟨t,e⟩ := (h.avail p).start
  rw [replacement,rootLine,lastLine,lineInitial (List.prefix_append X [C]) h.bound p,
    List.dropLast_concat] at e
  rw [op,lastLine,if_neg (by omega),if_pos rfl,expand,show copies (X++[C]) 1=copy (X++[C]) by rfl,
    e,List.length_append,List.length_singleton,Nat.add_sub_cancel,List.drop_left,List.dropLast_concat,
    List.length_cons,scan]
  have sub : X++F <+: scan t.length (X++F)
    (List.replicate X.length []++(T::List.replicate T.length []))
    (if T.isEmpty then t else t.map (raiseAfter (X.length+1) T.length)) := scanPrior ..
  obtain ⟨Y,g⟩ := sub
  change List.take (X.length+1) (scan t.length (X++F)
    (List.replicate X.length []++(T::List.replicate T.length []))
    (if T.isEmpty then t else t.map (raiseAfter (X.length+1) T.length)))=_
  rw [←g,List.append_assoc,List.take_length_add_append]
  have ne : F≠[] := List.ne_nil_of_length_pos (familySize ..)
  change X++List.take 1 (F++Y)=X++[F[0]?.getD default]
  cases f : F with
  | nil => exact (ne f).elim
  | cons => rfl
end OK

namespace Rewind
variable (d : Rewind X C s)
include d
theorem reads : Reads X C s := by
  have e := Path.single _ 1 (d.valid.sound.always 1)
  rw [d.act] at e;exact e
theorem out : OK X s := d.valid.read d.reads
theorem src : Source (line X C.pivot) C.pivot := d.valid.origin d.pos
theorem mapped : Mapped (move X C) (line X C.pivot) (takeRow X C) := (d.valid.data d.pos).1
theorem shaped : Shape (takeRow X C) (X.length+1) := (d.valid.data d.pos).2
theorem small (p : (line X C.pivot).period=1) : s=takeRow X C := by
  rw [d.first,gap,if_pos (Or.inl (d.mapped.per.trans p)),nativeEmpty]
theorem family (p : 1<(line X C.pivot).period) :
    FamilyData (takeRow X C) (X.length+1) (gap X (takeRow X C)) := by
  have r := d.src
  have l : 1<(takeRow X C).period := by rw [d.mapped.per];exact p
  have q : 2≤(takeRow X C).count := by
    rw [d.mapped.count];have:=r.sh.posCount;have:=r.kind.2;omega
  exact familyShape d.shaped l q (inGap (d.valid.sound.prefix (List.prefix_append X [C])).rows d.shaped)
theorem count : s.count=(line X C.pivot).count := by
  rcases Nat.eq_or_lt_of_le d.src.sh.pos with u|u
  · rw [d.small u.symm,d.mapped.count]
  rw [d.first,(d.family u).count (Nat.zero_le _),d.mapped.count,Nat.add_zero]
theorem pivot : s.pivot=move X C (line X C.pivot).pivot := by
  rcases Nat.eq_or_lt_of_le d.src.sh.pos with u|u
  · rw [d.small u.symm,d.mapped.pivot d.src.sh]
  rw [d.first,(d.family u).pivot,d.mapped.pivot d.src.sh]
theorem min : s.minPt=move X C (line X C.pivot).minPt := by
  have a := d.mapped.val (i:=0) (by have:=d.src.sh.longer;omega)
  rcases Nat.eq_or_lt_of_le d.src.sh.pos with u|u
  · rw [d.small u.symm];exact a
  rw [d.first,(d.family u).minAt (Nat.zero_le _)];exact a
theorem father : s.father=move X C (line X C.pivot).father := by
  rcases Nat.eq_or_lt_of_le d.src.sh.pos with u|u
  · rw [d.small u.symm,d.mapped.father d.src.sh]
  rw [d.first,(d.family u).father,d.mapped.father d.src.sh]
theorem cell (w : Cell (line X C.pivot) x y z) :
    Cell s (move X C x) (move X C y) (move X C z) := by
  have g := w.mapped d.src.sh d.mapped
  rcases Nat.eq_or_lt_of_le d.src.sh.pos with u|u
  · rw [d.small u.symm];exact g
  rw [d.first];exact ((d.family u).cells (Nat.zero_le _)).mpr (.inl g)
theorem short (p : (line X C.pivot).count+1=(line X C.pivot).period) :
    s.count+1=s.period := by
  have l : 1<(line X C.pivot).period := by have:=d.src.sh.posCount;omega
  rw [d.first]
  apply (d.family l).short (Nat.zero_le _)
  rw [d.mapped.count,d.mapped.per];exact p

end Rewind
end IBLP.Shift
