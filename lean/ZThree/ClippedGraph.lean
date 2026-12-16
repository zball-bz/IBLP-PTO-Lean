import ZThree.Clip

/-! The clipped map is represented by a graph in W, and by
the very same graph throughout higher stages. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T X : Space D} {x y z g h : Obj D} {r : ℕ}
    {f γ : Obj D → Obj D}

def ReadsClip (S : Space D) (g h x y : Obj D) :=
  ∃ z, before z g ∧ At g x z ∧
    ((mem z (level S) ∧ y=z) ∨
      (¬mem z (level S) ∧
        ((Ordinal x ∧ At h x y) ∨ (¬Ordinal x ∧ y=natObj D D.B.zero))))

theorem clip_test (n : Numerical W) (p : W.has (level S)) (u : W.has g) (v : W.has h) :
    Link W (ReadsClip S g h) := by
  intro X τ x y a b
  refine exEarlier (Mark.const u) ?_
  intro Y υ π m z t
  have j := m.mark a
  have k := m.mark b
  have l := t.mem (Mark.const p)
  exact ((Mark.const u).entry j t).and ((l.and (k.eq t)).or (l.neg.and
    ((j.ordinal.and ((Mark.const v).entry j k)).or (j.ordinal.neg.and
      (k.eq (Mark.const n.zero))))))

theorem clip_value (l : X < K) (u : ∀ i v, At g i v ↔ mem i (level X) ∧ f i=v)
    (v : ∀ i w, At h i w ↔ mem i (ordinal K) ∧ γ i=w) (p : mem x (level X)) :
    ReadsClip S g h x y ↔ clip S γ f x=y := by
  have z := (u x _).mpr ⟨p,rfl⟩
  have e : ReadsClip S g h x y ↔
      ((Inside S (f x) ∧ y=f x) ∨ (¬Inside S (f x) ∧
        ((Ordinal x ∧ At h x y) ∨ (¬Ordinal x ∧ y=natObj D D.B.zero)))) := by
    simp only [ReadsClip,mem_level]
    constructor
    · rintro ⟨w,_,d,l⟩
      obtain rfl := ((u _ _).mp d).2
      exact l
    exact fun t => ⟨_,z.bounds.2,z,t⟩
  rw [e]
  by_cases m : Inside S (f x)
  · simp [m,clip_keep,eq_comm]
  by_cases o : Ordinal x
  · have k := below_kappa l ((mem_ordinal X _).mpr ⟨(mem_level _ _).mp p,o⟩)
    simp [m,o,v,k,clip_ordinal]
  simp [m,o,clip_other,eq_comm]

theorem Band.clip_map (b : Band W K S T γ) (w : Working W (r+1) (ordinal K))
    (l : X < K) (s : W.has (ordinal S)) (d : SetMap W (level X) f) :
    SetMap W (level X) (clip S γ f) := by
  obtain ⟨g,u,e⟩ := d
  obtain ⟨h,v,t⟩ := b.graph
  have a := Scope.lower_level (Scope.down w.first.1 (ordinal_lt.mpr l))
  obtain ⟨r,q,z⟩ := Link.table (clip_test w.numbers (Scope.lower_level s) u v) a
    (Scope.lower_level b.upper)
  refine ⟨r,q,fun x y => (z x y).trans (and_congr_right ?_)⟩
  intro p
  rw [clip_value l e t p]
  exact and_iff_right_of_imp fun k => k ▸ (mem_level _ _).mpr
    (b.clip_inside w l f ((mem_level _ _).mp p))

theorem high_graph (w : Working W (r+1) (ordinal K)) (l : X < K)
    (t : W.has (ordinal T)) (m : High W K (ordinal T))
    (p : SetMap W (level X) f) (a : ∀ x, Inside X x → Inside T (f x)) :
    ∃ g, Inside T g ∧ GraphOf (level X) f g := by
  have v := Scope.lower_level (Scope.down w.first.1 (ordinal_lt.mpr l))
  obtain ⟨g,h,e⟩ := p.clean v
  have y := e.mapOn (b:=level T) (fun _ k => (mem_level _ _).mpr (a _ ((mem_level _ _).mp k)))
  have q := (w.countable_stage (ordinal_lt.mpr l)).trans (y.cover v h) w.numbers.omega v h
  have u := (high_iff t).mp m
  have s := Height.Lt.trans l u.2.1
  have sub : Sub (level X) (level T) := fun _ k =>
    (mem_level _ _).mpr (((mem_level _ _).mp k).up s.1)
  exact ⟨g,m.closes w t h q (y.1.inside u.1 sub (.refl _)),e⟩

#print axioms Band.clip_map
#print axioms high_graph
end GapStudy.ThreeSort.Local.Obj
