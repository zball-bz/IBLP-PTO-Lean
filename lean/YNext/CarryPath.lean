import YNext.Precise

/-! Transport of ancestor paths through any block. It suffices for the
top vertex to be in the sending domain: all its predecessors in the
forest belong to that domain automatically. -/
namespace YNext.Exact
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock
variable {k : Block} {X : Diagram} {x y z u v m : ℕ}
variable (h : AtBlock k)
include h

theorem control : Regular k.X k.C k.X.length := by
  rw [Block.C,←activeLine]
  exact Regular.of_path h.std ⟨h.ne,le_rfl⟩

theorem can_edge (e : Qedge k.X x y) (g : CanSend k.C y) : CanSend k.C x := by
  have l := e.lt
  rcases lt_or_ge y k.P with ly|hy
  · intro ax ux
    have ay : k.A≤y := (show k.A≤x from ax).trans l.le
    have m : y ∈ k.C.pts := List.mem_of_mem_take (g ay ly)
    have w := (control h).sh
    have a := w.oldLoc m ly
    have b := Line.indexValue m
    cases eq : k.C.pts.idxOf y with
    | zero =>
      rw [eq] at b
      exact (Nat.not_le_of_gt l (by rw [←b];exact ax)).elim
    | succ i =>
      rw [eq] at a b
      have d := (control h).front.edge i (by omega)
      rw [show i+1=i.succ by rfl,b] at d
      rw [←e.father,d.father]
      exact (w.domain (k.C.idxMem (show i<k.C.pts.length by have := w.within;omega)))
        (by rw [←d.father,e.father];exact ax) (by rw [←d.father,e.father];exact ux)
  have s := (h.source hy e.bound).sh
  rw [←e.father]
  exact h.dom hy e.bound ((k.row y).idxMem (j:=(k.row y).pts.length-2) (by have:=s.longer;omega))

theorem can (a : Under k.X x y) (g : CanSend k.C y) : CanSend k.C x := by
  induction a with
  | refl => exact g
  | step _ e ih => exact ih (can_edge h e g)

theorem prior : k.Q <+: out k := by
  rw [←h.before]
  exact h.front_out le_rfl h.room.le

theorem middle (g : CanSend k.C y) (ay : k.A≤y) (ly : y<k.P) :
    k.φ y = k.prev (shiftPt k.X y) ∧ shiftPt k.X y < k.X.length ∧
    CanSend k.C (shiftPt k.X y) ∧ Under k.X (shiftPt k.X y) k.X.length := by
  have m : y ∈ k.C.pts := List.mem_of_mem_take (g ay ly)
  have d := (control h).sh.mapLow m ay ly
  have t : shiftPt k.X y ∈ k.C.pts := List.mem_of_mem_drop d.2.2.2
  exact ⟨h.middle ay ly m,d.2.2.1,(control h).sh.domain t,(control h).filled _ t⟩

theorem trans_low (e : Qedge k.X x y) (g : CanSend k.C y) (ay : k.A≤y) (ly : y<k.P) :
    k.φ x=k.prev (shiftPt k.X x) ∧ Under k.X (shiftPt k.X x) (shiftPt k.X y) := by
  have mx := can_edge h e g
  have m := middle h g ay ly
  have xy := h.order mx g e.lt
  rcases lt_or_ge x k.A with l|l
  · have f : shiftPt k.X x=x := by rw [shiftPt,Line.ap,if_pos l]
    have t : Under k.X y k.X.length :=
      (control h).filled _ (List.mem_of_mem_take (g ay ly))
    exact ⟨by rw [f,h.old _ l];exact (h.siteOld l k.m).symm,
      ((show Under k.X (shiftPt k.X x) k.X.length by
        rw [f];exact (Under.one e).trans t).left m.2.2.2 xy.le)⟩
  have p := middle h mx l (e.lt.trans ly)
  exact ⟨p.1,p.2.2.2.left m.2.2.2 xy.le⟩

theorem map_step (older : ∀ {u v}, Under k.X u v → v<k.X.length → CanSend k.C v →
    Under k.Q (k.prev u) (k.prev v))
    (e : Qedge k.X x y) (room : y<k.X.length) (g : CanSend k.C y) :
    Under (out k) (k.φ x) (k.φ y) := by
  rcases lt_or_ge y k.P with ly|hy
  · rcases lt_or_ge y k.A with a|a
    · rw [h.old _ a,h.old _ (e.lt.trans a)]
      exact .one ((e.initial (List.dropLast_prefix _) (by rw [List.length_dropLast];omega)).lift
        h.retained)
    have t := trans_low h e g a ly
    have m := middle h g a ly
    rw [t.1,m.1]
    exact (older t.2 m.2.1 m.2.2.1).extend (prior h)
  rw [←e.father]
  exact edge h hy room

theorem map_with (older : ∀ {u v}, Under k.X u v → v<k.X.length → CanSend k.C v →
    Under k.Q (k.prev u) (k.prev v))
    (e : Under k.X x y) (room : y<k.X.length) (g : CanSend k.C y) :
    Under (out k) (k.φ x) (k.φ y) := by
  induction e with
  | refl => exact .refl
  | step _ e ih =>
    exact (ih (e.lt.trans room) (can_edge h e g)).trans (map_step h older e room g)

omit h in
theorem all {X : Diagram} (p : Path D X) (a : 0<(active X).pivot) (m : ℕ)
    (e : Under X x y) (room : y<X.length) (g : CanSend (active X) y) :
    Under (expand X m) (site X m x) (site X m y) := by
  induction m generalizing x y with
  | zero =>
    exact (e.trim (List.dropLast_prefix X) (by rw [List.length_dropLast];omega)).extend (scanPrior ..)
  | succ m ih =>
    exact map_with (AtBlock.all p a m) (fun d l q => ih d l q) e room g

theorem transport (e : Under k.X x y) (room : y<k.X.length) (g : CanSend k.C y) :
    Under (out k) (k.φ x) (k.φ y) :=
  all h.std h.pos (k.m+1) e room g

theorem high (e : Under k.X x y) (room : y<k.X.length) (l : k.P≤y) :
    Under (out k) (k.φ x) (k.φ y) :=
  transport h e room (fun _ a => (Nat.not_lt_of_ge l a).elim)

#print axioms can
#print axioms transport
end YNext.Exact
