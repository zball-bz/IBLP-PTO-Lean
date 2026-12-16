import ZThree.Relay

/-! Compression of a pending relay. The entire new map is in
the prescribed larger high stage and the required initial pieces
are each in the corresponding image stage. All low outputs and
all composites whose old range was low survive unchanged.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T X Y V B : Space D} {p q P u v x g : Obj D}
    {r : ℕ} {f j γ : Obj D → Obj D}

theorem Band.middle_map (b : Band W K S T γ)
    (w : Working W (r+1) (ordinal K)) (s : W.has (ordinal S))
    (k : X < K) (d : SetMap W (level X) f)
    (l : Y < X) (m : counts D < Y) (e : ordinal V=γ (ordinal Y)) :
    LocalMap Y V (clip S γ f) := by
  have a := Height.Lt.trans l k
  have t := ordinal_lt.mpr a
  have i := b.mid _ t
  have n := b.graph.output t
  have c := b.clip_map w k s d
  have y := Scope.lower_level (Scope.down w.first.1 t)
  have h : Sub (level Y) (level X) := fun _ z =>
    (mem_level _ _).mpr (((mem_level _ _).mp z).up l.1)
  refine map_local w (c.sub y h) a m (.inr (e.symm ▸ i)) (e.symm ▸ n) ?_
  intro z p
  exact b.clip_less k (p.up l.1) t w (fun o => (mem_ordinal _ _).mpr ⟨p,o⟩) e

theorem Position.beyond (w : Working W (r+1) (Obj.ordinal K))
    (p : Position W K (Obj.ordinal Y) q) : counts D < Y := by
  rcases p with h|h
  · exact ordinal_lt.mp (h.allowed w).2
  exact ordinal_lt.mp h.2.1.2

theorem Band.clip_protected (b : Band W K S T γ)
    (w : Working W (r+1) (ordinal K)) (s : W.has (ordinal S))
    (k : X < K) (d : SetMap W (level X) f) (h : Relay W K P p u v X B f) :
    Protected W K P p u X (clip S γ f) := by
  intro Y l m q e t
  by_cases a : Inside S (f (ordinal Y))
  · obtain ⟨V,r,i,n⟩ := h.moves _ l m _ e t
    exact ⟨V,(clip_keep a).trans r,i,n.change (h.initial l m e t a)⟩
  have x := b.mid _ (ordinal_lt.mpr (Height.Lt.trans l k))
  obtain ⟨V,z⟩ := all_ordinals x.1.1
  refine ⟨V,(clip_ordinal a (ordinal_ord _)).trans z.symm,
    .inl (.inr (z.symm ▸ x)),b.middle_map w s k d l (t.beyond w) z⟩

theorem Band.compress (b : Band W K S T γ)
    (w : Working W (r+1) (ordinal K)) (s : W.has (ordinal S))
    (h : Relay W K P p u v X B f) (m : W.has (ordinal B))
    (t : Inside S v) (l : counts D < X) :
    Relay W K P p u v X T (clip S γ f) := by
  have k := h.localMap.countable w m
  have d := h.localMap.internal m
  have new := map_local w (b.clip_map w k s d) k l (.inr b.tall) b.upper
    (fun _ => b.clip_inside w k f)
  exact ⟨new,b.clip_strict k h.ord,
    (clip_keep (show Inside S (f u) from h.first.symm ▸ t)).trans h.first,
    b.clip_protected w s k d h⟩

theorem clip_composite (s : ∀ x, Inside Y x → Inside S (f (j x))) :
    ∀ x, Inside Y x → (clip S γ f ∘ j) x=(f ∘ j) x :=
  fun _ a => clip_keep (s _ a)

theorem clip_full_graph (t : GraphOf (level Y) (f ∘ j) g)
    (s : ∀ x, Inside Y x → Inside S (f (j x))) :
    GraphOf (level Y) (clip S γ f ∘ j) g :=
  t.agrees fun _ a => clip_composite s _ ((mem_level _ _).mp a)

#print axioms Band.compress
#print axioms Relay.initial
#print axioms clip_full_graph
end GapStudy.ThreeSort.Local.Obj
