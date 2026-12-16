import Station.Rolling

namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {m s t c i j n u v w x y d a b : ℕ} {B E L : Book} {k : Block} {f F : Fn} {X : Diagram}

/-- The lower cells at a horizontal joint have to be read from
the previously completed block. No use is made of a horizontal
arrow in the overwritten top cell. -/
theorem carry_low (p : Direct m B t v x u y f) (l : cell m y t < cell m c s)
    (h : s≤m+1) (a : 0<c ∨ u=0) (z : Front B E u (floorAt m c s))
    (q : ∀ i, i<c → F i=i)
    (r : ∀ t, t<s → Horiz m E t u c (F c)) :
    Sent m E u u F t v x y f := by
  have e := p.edge.move (z.low (by unfold floorAt;unfold cell at *;omega))
  rcases (cell_order p.wire.grade h).mp l with k|⟨rfl,k⟩
  · constructor
    · rintro rfl
      have x0 := (e.wire.progress rfl).trans k
      rw [q _ x0,q _ k]
      exact e.jump
    intro g
    rw [q _ k]
    exact e.replace fun _ l => (q _ ((e.wire.inc.room l).trans_lt k)).symm
  have d := r t k
  constructor
  · rintro rfl
    rw [q _ (e.wire.progress rfl)]
    exact e.chain d
  intro t
  have y0 := a.resolve_right (Nat.ne_of_gt (Nat.zero_lt_of_lt t))
  have x0 : 0<x := Nat.pos_of_ne_zero (fun z => y0.ne' (e.wire.no_aux t z))
  apply (e.comp d (.inr (.inl x0))).replace
  intro i b
  rw [Function.comp_apply,Function.comp_apply]
  rcases b.eq_or_lt with rfl|l
  · rw [e.wire.last,jump_at (d.wire.progress rfl).le]
  rw [q _ (e.wire.lower l),jump_old _ (e.wire.lower l)]

structure RunState (m : ℕ) (B E : Book) (u c j s : ℕ) (X : Diagram) (b : ℕ) : Prop where
  path : Trail m E (expand X b) u (floorAt m (repeats c j b j) s)
  early : Front B E u (floorAt m j s)
  moved : ∀ a, a≤b → Drift m B E u u (floorAt m j s) (repeats c j a)
  last : ∀ x, x≤floorAt m j s → (E u).atN (span m (repeats c j b) x) = site X b ((B u).atN x)

theorem Rolling.starting (p : Rolling m B u c j s X) : RunState m B B u c j s X 0 := by
  have d : SameRows X (expand X 0) ((B u).atN (floorAt m j s)) := by
    rw [expand_zero]
    exact (SameRows.of_prefix (List.dropLast_prefix _) (by
      have := p.far;rw [List.length_dropLast];omega)).symm
  refine ⟨?_,.refl ..,?_,?_⟩
  · rw [repeats_zero]
    exact p.path.move (.refl ..) p.path.long le_rfl d (p.valid.trans (by
      rw [expand_zero];exact Path.ofPrefix (List.dropLast_prefix _)))
  · intro a e
    rw [Nat.eq_zero_of_le_zero e,repeats_zero]
    exact Drift.same ..
  intro x _
  rw [repeats_zero,span_id]
  rfl

theorem floor_mono (e : i≤j) : floorAt m i s ≤ floorAt m j s :=
  Nat.add_le_add_right (wall_mono e) _

namespace RunState
variable (p : RunState m B E u c j s X b) (r : Rolling m B u c j s X)
include p r

theorem below (e : t<s) : Horiz m E t u c (repeats c j b j) := by
  suffices g : ∀ a, a≤b → Horiz m E t u c (repeats c j a j) from g _ le_rfl
  have v := r.low t e
  have l : cell m j t ≤ floorAt m j s := by unfold floorAt cell;omega
  intro a h
  induction a with
  | zero =>
    rw [repeats_zero]
    exact v.move (p.early.low l)
  | succ a ih =>
    have z := (p.moved _ h).here v l
    rw [repeats_next r.wide.le] at z
    exact (ih (by omega)).chain z

theorem before (l : x<cell m c s) :
    (E u).atN (span m (repeats c j (b+1)) x) =
    (Block.mk X b).φ ((B u).atN x) := by
  rcases lt_or_ge x (wall m c) with q|q
  · have u0 := r.covered
    have low : (B u).atN x<(IBLP.active X).minPt :=
      (r.path.track.strict q ((wall_lt ..).le.trans u0)).trans_eq r.start.symm
    have h := span_same (f:=repeats c j (b+1)) (g:=id) q (fun _ l => repeats_low l)
    rw [h,span_id,(r.stage b).old _ low,p.early.addr _ (l.le.trans u0)]
  obtain ⟨i,rfl⟩ : ∃ i, x=wall m c+i := ⟨x-wall m c,by omega⟩
  have t : i<1+s := by unfold cell at l;omega
  have d := wallOffset r.limit t
  have h : wall m j+i ≤ floorAt m j s := by unfold floorAt;omega
  have e := p.last _ h
  rw [span_at _ _ _ d] at e
  rw [span_at _ _ _ d,repeats_next r.wide.le,r.rung b t]
  exact e

theorem seam :
    Seam m B E u u c s (floorAt m j s) ((b+1)*(j-c)) (repeats c j (b+1)) ⟨X,b⟩ := by
  have g := r.wide
  have y : 0<repeats c j (b+1) c := by
    rw [repeats_next g.le]
    exact (Nat.zero_lt_of_lt g).trans_le (repeats_le ..)
  refine ⟨r.source b,p.early.old,le_rfl,repeats_strict ..,?_,y,fun _ e => repeats_at e,?_,
    fun _ l => p.before r l,?_⟩
  · intro h
    exact repeats_low (r.allow.resolve_right (fun t => h.ne' t.1))
  · rw [repeats_next g.le]
    exact p.path.rim le_rfl (SameRows.of_prefix (Exact.prior (r.stage b)) p.path.end_room)
  intro t v x z f h l
  have e := (floor_mono (m:=m) (s:=s) g.le)
  exact carry_low h l r.limit (r.allow.imp_right And.left) (p.early.low e)
    (fun _ k => repeats_low k) (fun t a => by rw [repeats_next g.le];exact p.below r a)

#print axioms seam
end RunState
end GapStudy.Station
