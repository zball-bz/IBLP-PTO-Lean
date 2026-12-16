/- Adapted from OneYTruth/Gap/{HistoryWindow,HistoryRoom}.lean, Phyrion1343/WO-PTO-Lean
   b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0, see
   ../LICENSE-WO-PTO-Lean. Here only KP and its natural number
   object are used. No HeadData structure is assumed. -/
import KPLevels.Absolute

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u x y z : U}
namespace Core
open Formula Parse Parse.Inside Levels.History
variable {f : U}
variable (H : Core V) (tr : Head.Trans V a) (w : Mem V H.omega a)
    (room : SafeHull V a)

include tr w in
theorem finite_iff (n : Inside V a) :
    FiniteOrd (inner V a) n ↔ FiniteOrd V n.val := by
  constructor
  · intro l b h
    exact H.least.2 b h _ (l ⟨_,w⟩ ((Inside.inductive_iff tr _).mpr H.least.1))
  exact fun l b h => l b.val ((Inside.inductive_iff tr _).mp h)

def passage (H : Core V) (tr : Head.Trans V a) (w : Mem V H.omega a) :
    Passage (inner V a) V where
  e := ⟨Subtype.val,Subtype.val_injective⟩
  mem _ _ := Iff.rfl
  down x y m := ⟨⟨y,tr _ x.property _ m⟩,rfl⟩
  finite := finite_iff H tr w

theorem read_plain (H : Core V) (w : Mem V H.omega a) : Def V {id} (Read V a) := by
  let σ := update (update (fun _ => H.omega) 13 a) 1 a
  refine ⟨_,Bound.syntax_small,fun i x => update σ 0 x i,?_,?_⟩
  · intro i
    by_cases e : i=0
    · subst i;simp only [update_self];exact ident
    simp only [update_of_ne e];exact .const _
  intro f
  change (Mem V f a ∧ EdgeCode.Sat V (HeadTest.form Bound.candidate)
    (update σ 0 f)) ↔ Read V a f
  have eq (m : Mem V f a) :
      EdgeCode.Sat V (HeadTest.form Bound.candidate) (update σ 0 f) ↔
        ∃ n, Well (inner V a) ⟨f,m⟩ n := by
    let ρ : ℕ → Inside V a := update (fun _ => ⟨H.omega,w⟩) 0 ⟨f,m⟩
    have fit : ∀ j, update σ 0 f (HeadTest.slot j) = (ρ j).val := by
      intro j
      by_cases e : j = 0
      · subst j; simp [σ,ρ,HeadTest.slot]
      by_cases u : j = 1
      · subst j; simp [σ,ρ,HeadTest.slot]
      simp (disch := omega) only [σ,ρ,HeadTest.slot,if_neg e,if_neg u,update_of_ne]
    have g := form_inner (σ := ρ) (τ := update σ 0 f) (p := a) (q := Bound.candidate)
      (.exists' _ rfl (well_matrix _ _)) (by simp [σ]) fit
    simpa (disch := decide) only [EdgeCode.Sat,Bound.candidate,Real,well_real,ρ,
      update_self,update_of_ne] using g
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨n,h⟩ := (eq m).mp e
    exact ⟨_,_,rfl,h⟩
  rintro ⟨x,n,rfl,h⟩
  exact ⟨x.property,(eq x.property).mpr ⟨n,h⟩⟩

variable {u r e m q : Inside V a}
include room in
theorem close_inner (h : Tree (inner V a) e) (l : FiniteOrd (inner V a) m)
    (k : Shape (inner V a) e u m q) : Well (inner V a) u m := by
  obtain ⟨s,t,p⟩ := room.closed.add _ _ e.property u.property
  let b : Inside V a := ⟨s,t⟩
  have add (z : Inside V a) : Mem (inner V a) z b ↔ Mem (inner V a) z e ∨ z = u :=
    (p z.val).trans (or_congr Iff.rfl Subtype.val_inj)
  have sub z (v : Mem (inner V a) z e) := (add _).mpr (.inl v)
  refine ⟨k.arity,b,(add _).mpr (.inr rfl),fun z v => ?_⟩
  rcases (add _).mp v with v|rfl
  · exact (h _ v).mono sub
  exact ⟨m,q,l,k.mono sub⟩

include H tr w room in
theorem leaf_inner (l : FiniteOrd (inner V a) m)
    (k : Node (inner V a) u m 0 q ∨ Node (inner V a) u m 1 q)
    (h : Leaf (inner V a) m q) : Well (inner V a) u m := by
  obtain ⟨z,b,o⟩ := H.least.1.1
  exact close_inner room (e := ⟨z,tr _ w _ b⟩) (q := q)
    (fun x s => (o _ s).elim) l (.inl ⟨k,h⟩)

include room in
theorem fork_inner (l : FiniteOrd (inner V a) m)
    (k : Node (inner V a) u m 3 q)
    (t : Graph.Pair (inner V a) q r e)
    (hx : Well (inner V a) r m) (hy : Well (inner V a) e m) :
    Well (inner V a) u m := by
  obtain ⟨b,s,u',c⟩ := hx
  obtain ⟨d,v,y',f⟩ := hy
  obtain ⟨g,j,z⟩ := room.join s.property v.property
  let x : Inside V a := ⟨g,j⟩
  have left (h : Inside V a) (l : Mem (inner V a) h s) :
      Mem (inner V a) h x := (z _).mpr (.inl l)
  have right (h : Inside V a) (l : Mem (inner V a) h v) :
      Mem (inner V a) h x := (z _).mpr (.inr l)
  have ok (h : Inside V a) (p : Mem (inner V a) h x) : Good (inner V a) x h :=
    ((z h.val).mp p).elim (fun a => (c _ a).mono left) (fun a => (f _ a).mono right)
  exact close_inner room ok l (q := q) (.inr (.inr (.inl
    ⟨k,r,e,t,⟨left _ u',b⟩,right _ y',d⟩)))


include H tr w in
theorem read_arity (r : Read V a f) (h : Arity V f m.val) :
    ∃ x : Inside V a, x.val = f ∧ Well (inner V a) x m := by
  obtain ⟨x,y,rfl,u⟩ := r
  obtain ⟨_,s⟩ := ((passage H tr w).arity x m).mpr h
  obtain ⟨_,t⟩ := u.1
  obtain rfl := s.fst t
  exact ⟨x,rfl,u⟩

include H tr w room

theorem read_pair (v : Graph.Pair V p r.val e.val) :
    ∃ z : Inside V a, z.val = p ∧ Graph.Pair (inner V a) z r e := by
  obtain ⟨z,t,u⟩ := room.closed.pair _ _ r.property e.property
  exact ⟨⟨z,t⟩,H.same_pair u v,((passage H tr w).pair _ _ _).mpr u⟩

theorem read_node {k : ℕ} (h : Node V f m.val k q.val) :
    ∃ z : Inside V a, z.val = f ∧ Node (inner V a) z m k q := by
  obtain ⟨t,c,r,s,num⟩ := h
  let b : Inside V a := ⟨c,tr _ w _ (H.tag k num)⟩
  obtain ⟨u,rfl,p⟩ := read_pair H tr w room (r := b) (e := q) s
  obtain ⟨x,e,t⟩ := read_pair H tr w room (r := m) (e := u) r
  exact ⟨x,e,u,b,t,p,((passage H tr w).numeral _ _).mpr num⟩

theorem leaf_read (l : FiniteOrd (inner V a) m)
    (k : Node V f m.val 0 p ∨ Node V f m.val 1 p) (h : Leaf V m.val p) :
    Read V a f := by
  obtain ⟨i,j,q,mi,mj⟩ := h
  let u : Inside V a := ⟨i,tr _ m.property _ mi⟩
  let v : Inside V a := ⟨j,tr _ m.property _ mj⟩
  obtain ⟨b,rfl,r⟩ := read_pair H tr w room (r := u) (e := v) q
  have leaf : Leaf (inner V a) m b := ⟨u,v,r,mi,mj⟩
  rcases k with k|k
  · obtain ⟨x,e,v⟩ := read_node H tr w room k
    exact ⟨x,m,e,leaf_inner H tr w room l (.inl v) leaf⟩
  obtain ⟨x,e,v⟩ := read_node H tr w room k
  exact ⟨x,m,e,leaf_inner H tr w room l (.inr v) leaf⟩

theorem climb (g : Good V d f)
    (four : ∀ u, Mem V u d → Parse.Descent.Path V 4 f u → Read V a u)
    (six : ∀ u, Mem V u d → Parse.Descent.Path V 6 f u → Read V a u) :
    Read V a f := by
  obtain ⟨n,p,l,k⟩ := g
  let b : Inside V a := ⟨n,tr _ w _ (l _ H.least.1)⟩
  have num := (finite_iff H tr w b).mpr l
  rcases k with ⟨k,h⟩|⟨k,m,r⟩|⟨k,i,j,q,⟨mi,ai⟩,mj,aj⟩|⟨k,n,s,m,r⟩
  · exact leaf_read H tr w room num k h
  · obtain ⟨u,rfl,h,ds,e,t⟩ := read_arity H tr w (m := b)
      (four _ m (k.down (i := 0) rfl)) r
    obtain ⟨x,l,v⟩ := read_node H tr w room (m := b) k
    exact ⟨x,b,l,close_inner room t num (q := u) (.inr (.inl ⟨v,e,h⟩))⟩
  · obtain ⟨i,rfl,hi⟩ := read_arity H tr w (m := b) (six _ mi (k.down (i := 2)
      (Parse.Descent.below (k := 0) q (.inl rfl) rfl))) ai
    obtain ⟨j,rfl,hj⟩ := read_arity H tr w (m := b) (six _ mj (k.down (i := 2)
      (Parse.Descent.below (k := 0) q (.inr rfl) rfl))) aj
    obtain ⟨u,rfl,v⟩ := read_pair H tr w room q
    obtain ⟨x,l,w'⟩ := read_node H tr w room (m := b) k
    exact ⟨x,b,l,fork_inner room num w' v hi hj⟩
  · obtain ⟨u,y,rfl,t⟩ := four _ m (k.down (i := 0) rfl)
    obtain ⟨_,g⟩ := ((passage H tr w).arity u y).mp t.1
    obtain ⟨_,v⟩ := r
    obtain rfl := g.fst v
    obtain ⟨x,l,c⟩ := read_node H tr w room (m := b) k
    obtain ⟨h,ds,e,z⟩ := t
    exact ⟨x,b,l,close_inner room z num (q := u)
      (.inr (.inr (.inr ⟨c,y,((passage H tr w).succ _ _).mpr s,e,h⟩)))⟩

theorem syntax_closed : Inside.Syntax V a := by
  intro f n h
  obtain ⟨⟨x,p⟩,d,m,t⟩ := h
  have a0 : ∀ z, Mem V z d → Read V a z := by
    apply H.descend ((Def.mem ident (.const d)).imp (read_plain H w))
    intro z h k l
    exact climb H tr w room (t z l) (fun _ b e => h _ e b) (fun _ b e => k _ e b)
  obtain ⟨x,y,rfl,t⟩ := a0 _ m
  obtain ⟨_,s⟩ := ((passage H tr w).arity _ _).mp t.1
  exact ⟨x,y,rfl,p.fst s,t⟩

omit H tr w room in
def asWindow (G : Core V) (h : SafeHull V a) (e : Mem V G.omega a) :
    Parse.Window (inner V a) V where
  toPassage := passage G h.1 e
  read := syntax_closed G h.1 e h
  nums := fun n => ⟨⟨_,h.1 _ e _ (n _ G.least.1)⟩,rfl⟩

omit tr in
theorem history [Nonempty U] (i g x : Inside V a) :
    Levels.History.Runs (inner V a) i g x ↔ Levels.History.Runs V i.val g.val x.val :=
  (asWindow H room w).kp_history_absolute H i g x

#print axioms history
end Core
end
end GapStudy.Separation
