import ZThree.ClippedGraph

/-! The pointwise and local requirements on a relay map. At a
condition p the same obligations are imposed at every stronger
condition at which the input is a position. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T X Y V B : Space D} {p q P u v x g : Obj D}
    {r : ℕ} {f j γ : Obj D → Obj D}

def Protected (W : Scope D) (K : Space D) (P p u : Obj D)
    (X : Space D) (f : Obj D → Obj D) :=
  ∀ Y : Space D, Y < X → (mem u (ordinal Y) ∨ u=ordinal Y) →
    ∀ q, Stronger P p q → Position W K (ordinal Y) q →
      ∃ V, f (ordinal Y)=ordinal V ∧ Position W K (ordinal V) q ∧ LocalMap Y V f

structure Relay (W : Scope D) (K : Space D) (P p u v : Obj D)
    (X B : Space D) (f : Obj D → Obj D) : Prop where
  localMap : LocalMap X B f
  ord : StrictOrd X f
  first : f u=v
  moves : Protected W K P p u X f

theorem GraphOf.agrees {a : Obj D} (h : GraphOf a f g)
    (t : ∀ x, mem x a → j x=f x) : GraphOf a j g := by
  intro z
  exact (h _).trans (exists_congr fun i => and_congr_right fun m => by rw [t _ m])

theorem LocalMap.change (h : LocalMap X B f) (e : ∀ x, Inside X x → j x=f x) :
    LocalMap X B j := by
  obtain ⟨g,m,q⟩ := h.graph
  exact ⟨fun _ a => (e _ a).symm ▸ h.into _ a,
    ⟨g,m,q.agrees fun _ p => e _ ((mem_level _ _).mp p)⟩,h.list⟩

theorem LocalMap.up (h : LocalMap X S f) (e : S ≤ T) : LocalMap X T f :=
  ⟨fun _ a => (h.into _ a).up e,
    h.graph.imp (fun _ b => ⟨b.1.up e,b.2⟩),h.list.imp (fun _ b => ⟨b.1.up e,b.2⟩)⟩

theorem LocalMap.internal (h : LocalMap X B f) (w : W.has (ordinal B)) :
    SetMap W (level X) f := by
  obtain ⟨g,t,m⟩ := h.graph
  exact ⟨g,Scope.down (Scope.lower_level w) ((mem_level _ _).mpr t),fun _ _ => m.read⟩

theorem LocalMap.countable (h : LocalMap X B f) (w : Working W (r+1) (ordinal K))
    (t : W.has (ordinal B)) : X < K := by
  obtain ⟨g,u,m⟩ := h.list
  have p : Countable W (level X) :=
    ⟨g,Scope.down (Scope.lower_level t) ((mem_level _ _).mpr u),m.2⟩
  exact w.first.small (p.sub fun _ l => (mem_level _ _).mpr ((mem_ordinal _ _).mp l).1)

theorem Relay.up (h : Relay W K P p u v X B f) (e : B ≤ T) :
    Relay W K P p u v X T f := ⟨h.localMap.up e,h.ord,h.first,h.moves⟩

theorem Relay.keep (h : Relay W K P p u v X B f) (e : Sub p q) :
    Relay W K P q u v X B f :=
  ⟨h.localMap,h.ord,h.first,fun _ a b _ k =>
    h.moves _ a b _ ⟨k.1,e.trans k.2⟩⟩

theorem Relay.initial (h : Relay W K P p u v X B f) (l : Y < X)
    (m : mem u (ordinal Y) ∨ u=ordinal Y) (k : Stronger P p q)
    (t : Position W K (ordinal Y) q) (w : Inside S (f (ordinal Y))) :
    ∀ x, Inside Y x → clip S γ f x=f x := by
  obtain ⟨U,d,_,e⟩ := h.moves _ l m _ k t
  rw [d] at w
  exact fun _ j => clip_keep ((e.into _ j).up (inside_ordinal.mp w).1)

#print axioms LocalMap.countable
#print axioms Relay.initial
end GapStudy.ThreeSort.Local.Obj
