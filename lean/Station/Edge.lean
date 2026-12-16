import Station.Wire

/-! The finite derivations at slots. For direct vertical rows the
last arrows occur in the same inductive family but can only be
vertical. The special horizontal change-of-segment rule is separate
from composition. -/
namespace GapStudy.Station
open IBLP

inductive Edge (m : ℕ) (B : Book) : ℕ → ℕ → ℕ → ℕ → ℕ → Fn → Prop where
  | row {s u i v j f} : Wire m B s u i v j f → Visible m B s u i v j f →
      (u<v → ∀ x, x < i → ∀ t, t≤m+1 → Edge m B t u x v (f x) f) →
      Edge m B s u i v j f
  | comp {s u i v j w k f g} : Edge m B s u i v j f → Edge m B s v j w k g →
      (u=w ∨ 0 < i ∨ k=0) → Edge m B s u i w k (g ∘ f)
  | replace {s u i v j f g} : Edge m B s u i v j f → Agree i f g → Edge m B s u i v j g
  | shift {s u i v j k f g} : Edge m B s u i u j f → Edge m B s u j v k g →
      u<v → Edge m B s v (g i) v k (jump (g i) k)

abbrev Horiz (m : ℕ) (B : Book) (s u i j : ℕ) := Edge m B s u i u j (jump i j)
def Through (m : ℕ) (B : Book) (s u i v j : ℕ) (f : Fn) :=
  ∀ t, t≤s → Edge m B t u i v j f
abbrev Across (m : ℕ) (B : Book) (s u i j : ℕ) := Through m B s u i u j (jump i j)

variable {m i j k n s t u v w x y z : ℕ} {f g h : Fn} {B E : Book}

namespace Edge

theorem wire (p : Edge m B s u i v j f) : Wire m B s u i v j f := by
  induction p with
  | row a _ _ _ => exact a
  | comp _ _ t a b => exact a.comp b t
  | replace _ e a => exact a.agree e
  | shift _ _ _ a b => exact Wire.across _ _ (a.horiz rfl).2.1 (b.lower (a.progress rfl))

theorem jump (p : Edge m B s u i u j f) : Horiz m B s u i j :=
  p.replace (p.wire.jump_eq rfl)

theorem across (e : i<j) (h : s≤m) (r : horizontal m B s u i j) :
    Horiz m B s u i j :=
  .row (Wire.across _ _ h e) (by rw [Visible,if_pos rfl];exact r) (fun h => (Nat.lt_irrefl _ h).elim)

theorem chain (a : Edge m B s u i u j f) (b : Edge m B s u j u k g) :
    Horiz m B s u i k := (a.comp b (.inl rfl)).jump

theorem preceding (p : Edge m B s u i v j f) (l : u<v) (q : x < i) (a : t≤m+1) :
    Edge m B t u x v (f x) f := by
  induction p generalizing x t with
  | row _ _ h _ => exact h l x q t a
  | @replace s u i v j f g h e ih =>
    rw [← e _ q.le]
    exact (ih l q a).replace (fun _ b => e _ (b.trans q.le))
  | shift => exact (Nat.lt_irrefl _ l).elim
  | @comp s u i v j w k f g h e d ih jh =>
    have b := h.wire.lower q
    have st := h.wire.levels
    have uv := e.wire.levels
    rcases st.eq_or_lt with rfl|p
    · have r := jh l b a
      rw [Function.comp_apply,h.wire.small rfl q]
      rw [h.wire.small rfl q] at r
      exact r.replace (fun _ t => by rw [Function.comp_apply,h.wire.small rfl (t.trans_lt q)])
    rcases uv.eq_or_lt with rfl|m'
    · rw [Function.comp_apply,e.wire.small rfl b]
      exact (ih p q a).replace (fun _ t => by
        rw [Function.comp_apply,e.wire.small rfl (h.wire.lower (t.trans_lt q))])
    have z : u=w ∨ 0<x ∨ (g ∘ f) x=0 := by
      rcases Nat.eq_zero_or_pos x with rfl|t
      · right;right
        rw [Function.comp_apply,h.wire.earlier p,e.wire.earlier m']
      exact .inr (.inl t)
    exact (ih p q a).comp (jh m' b a) z

end Edge

namespace Through
theorem wire (e : Through m B s u i v j f) : Wire m B s u i v j f := (e _ le_rfl).wire
theorem low (e : Through m B s u i v j f) (l : t≤s) : Through m B t u i v j f :=
  fun _ h => e _ (h.trans l)

theorem change (e : Through m B s u i v j f) (l : Agree i f g) : Through m B s u i v j g :=
  fun _ h => (e _ h).replace l

theorem comp (a : Through m B s u i v j f) (b : Through m B s v j w k g)
    (e : 0 < i) : Through m B s u i w k (g ∘ f) :=
  fun _ h => (a _ h).comp (b _ h) (.inr (.inl e))

theorem chain (a : Through m B s u i u j f) (b : Through m B s u j u k g) :
    Across m B s u i k := fun _ l => (a _ l).chain (b _ l)

theorem from_here (a : Through m B s u i u j f) : Across m B s u i j :=
  fun _ l => (a _ l).jump

theorem front (a : Through m B s u i v j f) (l : u<v) (d : x < i) :
    Through m B (m+1) u x v (f x) f :=
  fun _ t => (a _ le_rfl).preceding l d t

theorem transfer (a : Through m B s u i u j f) (b : Through m B s u j v k g)
    (h : u<v) : Across m B s v (g i) k := fun _ l => (a _ l).shift (b _ l) h

end Through
#print axioms Edge.preceding
end GapStudy.Station
