import Station.NewSegment

/-! Motion of a single segment while its strictly earlier source
segments are retained. Only the direct rows have to be verified.
In particular this covers the first segment of an arbitrary return. -/
namespace GapStudy.Station
variable {m s i j t u v w k l n x y z : ℕ} {f g F G : Fn} {B E : Book}

def Sent (m : ℕ) (E : Book) (v w : ℕ) (F : Fn) (s u i j : ℕ) (f : Fn) :=
  (u=v → Horiz m E s w (F i) (F j)) ∧
  (u<v → Edge m E s u i w (F j) (F ∘ f))

structure Drift (m : ℕ) (B E : Book) (v w n : ℕ) (F : Fn) : Prop where
  earlier : ∀ u, u<v → B u=E u
  levels : v ≤ w
  first : 0<v → F 0=0
  direct : ∀ ⦃s u i j f⦄, Direct m B s u i v j f → cell m j s≤n →
    (u<v → ∀ k, k < i → Through m E (m+1) u k w (F (f k)) (F ∘ f)) →
    Sent m E v w F s u i j f

theorem old_edge (p : Edge m B s u i v j f) (e : ∀ k, k≤v → B k=E k) :
    Edge m E s u i v j f :=
  p.move ⟨fun _ t => e _ t.le,fun _ _ => by rw [e _ le_rfl],fun _ _ => by rw [e _ le_rfl]⟩

theorem then_cross (p : Edge m E s u i w (F j) (F ∘ f)) (q : Horiz m E s w (F j) (F k))
    (l : Wire m B s u i v j f) (r : Wire m B s v j v k g) (a : 0 < i) :
    Edge m E s u i w (F k) (F ∘ g ∘ f) := by
  apply (p.comp q (.inr (.inl a))).replace
  intro x h
  simp only [Function.comp_apply]
  rcases h.eq_or_lt with rfl|t
  · rw [l.last,r.last,jump_at (q.wire.progress rfl).le]
  rw [jump_old _ (show F (f x) < F j from p.wire.lower t),r.small rfl (l.lower t)]

namespace Drift
variable (d : Drift m B E v w n F)
include d

theorem move (p : Edge m B s u i v j f) (l : cell m j s≤n) :
    Sent m E v w F s u i j f := by
  induction p with
  | row a t h ih =>
    apply d.direct ⟨a,t,h⟩ l
    exact fun r _ b _ z => (ih r _ b _ z d
      (((slot_lt (a.lower b) z).trans (wall_lt ..)).le.trans l)).2 r
  | @comp s u i v j q k f g p r h ip ir =>
    have b := ir d l
    rcases r.wire.levels.eq_or_lt with rfl|t
    · have a := ip d (((slot_lt (r.wire.progress rfl) p.wire.grade).trans (wall_lt ..)).le.trans l)
      refine ⟨fun r' => (a.1 r').chain (b.1 rfl),?_⟩
      intro y
      have pos : 0 < i := (h.resolve_left y.ne).resolve_right
        (Nat.ne_of_gt ((Nat.zero_le _).trans_lt (r.wire.progress rfl)))
      exact then_cross (a.2 y) (b.1 rfl) p.wire r.wire pos
    have v := p.wire.levels.trans_lt t
    have a := old_edge (E:=E) p (fun _ k => d.earlier _ (k.trans_lt t))
    refine ⟨fun l => (v.ne l).elim,fun _ => ?_⟩
    have k0 : 0 < i ∨ F k=0 := by
      rcases h.resolve_left v.ne with t'|t'
      · exact .inl t'
      exact .inr ((congrArg F t').trans (d.first (Nat.zero_lt_of_lt t)))
    exact a.comp (b.2 t) (.inr k0)
  | replace p e ih =>
    have h := ih d l
    exact ⟨h.1,fun k => (h.2 k).replace (fun x u => congrArg F (e _ u))⟩
  | shift p r a _ ih =>
    have t := old_edge (E:=E) p (fun _ k => d.earlier _ (k.trans_lt a))
    exact ⟨fun _ => t.shift ((ih d l).2 a) (a.trans_le d.levels),
      fun h => (Nat.lt_irrefl _ h).elim⟩

theorem here (p : Edge m B s v i v j f) (l : cell m j s≤n) :
    Horiz m E s w (F i) (F j) := (d.move p l).1 rfl

theorem front (p : Edge m B s u i v j f) (a : u<v) (l : cell m j s≤n) :
    Edge m E s u i w (F j) (F ∘ f) := (d.move p l).2 a

theorem through (p : Through m B s u i v j f) (a : u<v) (l : cell m j s≤n) :
    Through m E s u i w (F j) (F ∘ f) := fun _ e =>
  d.front (p _ e) a ((cell_mono le_rfl e).trans l)

theorem across (p : Through m B s v i v j f) (l : cell m j s≤n) :
    Across m E s w (F i) (F j) := fun _ e => d.here (p _ e) ((cell_mono le_rfl e).trans l)

theorem previous (p : Direct m B s u i v j f) (a : u<v) (l : cell m j s ≤ n)
    (t : k < i) : Through m E (m+1) u k w (F (f k)) (F ∘ f) :=
  d.through (p.prev a k t) a (((slot_lt (p.wire.lower t) le_rfl).trans (wall_lt ..)).le.trans l)

#print axioms move
end Drift
end GapStudy.Station
