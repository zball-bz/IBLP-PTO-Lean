import ReplayBlock.Insertion
import ReplayBlock.Unique

/-! Transport by induction on the target cell and the derivation.
At a last cell, the simultaneous ordinary arrows at the same
station have strictly smaller targets. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {m u v w i j r s t x y z n l : ℕ} {D : Layout m} {B : Book} {f g : Fn}

namespace Higher
variable (h : Higher D B v)
local notation "N" => (Page.stop (B v))
local notation "V" => D.cols B v
local notation "U" => D.cols B u
local notation "E" => D.dest B
include h

theorem one (d : Direct m B s u i v j f) (b : cell m j s≤N)
    (earlier : u<v → ∀ k, k < i → ∀ t, t≤m+1 → Extended D B t u k v (f k) f)
    (below : ∀ t, t<s → Edge m B t u i v j f → Extended D B t u i v j f) :
    Extended D B s u i v j f := by
  rcases d.wire.levels.eq_or_lt with rfl|e
  · exact Extended.horizontal d.wire (h.directH d b).edge
  have p := restriction d.wire b (earlier e)
  have q := h.lifted d e b p
  refine ⟨q.edge,p.space,?_⟩
  rintro rfl
  have w := h.simultaneous d b
  have root : Through m E (m+1) (D.level u) ((U) i) (D.level v) ((V) j) (grow U V f) := by
    intro t b
    rcases b.eq_or_lt with rfl|l
    · exact q.edge
    exact (below t l (w _ (Nat.le_of_lt_succ l))).edge
  intro a _
  exact ⟨h.last_inc d a,fun _ z t _ l => (h.additional d a p root z t l).edge⟩

theorem transmit_aux (n : ℕ) (d : Edge m B s u i w j f)
    (t : w≤v) (b : cell m j s≤(B w).stop) (p : w=v → cell m j s<n) :
    Extended D B s u i w j f := by
  induction n generalizing u i w j s f with
  | zero =>
    rcases t.eq_or_lt with rfl|l
    · exact False.elim (Nat.not_lt_zero _ (p rfl))
    exact (h.through _ l).extended d le_rfl b
  | succ n ih =>
    have smaller {s u i w j f} (d : Edge m B s u i w j f) (t : w≤v)
        (b : cell m j s≤(B w).stop) (p : w=v → cell m j s<n+1) :
        u≤v ∧ cell m i s≤(B u).stop ∧ (u=v → cell m i s<n+1) := by
      rcases d.wire.levels.eq_or_lt with rfl|q
      · have a := increasing_cells (y:=s) (d.wire.progress rfl) d.wire.grade
        exact ⟨t,a.le.trans b,fun e => a.trans (p e)⟩
      exact ⟨q.le.trans t,(cell_mono le_rfl d.wire.grade).trans (d.wire.limit q).le,
        fun e => False.elim ((q.trans_le t).ne e)⟩
    induction d with
    | @row s u i w j f a z r _ =>
      have d : Direct m B s u i w j f := ⟨a,z,r⟩
      rcases t.eq_or_lt with rfl|l
      · apply h.one d b
        · intro y k q t e
          have l := ((slot_lt (a.lower q) e).trans (wall_lt m j s))
          exact ih (r y k q t e) le_rfl (l.le.trans b)
            (fun _ => l.trans_le (Nat.le_of_lt_succ (p rfl)))
        intro t e w
        have l : cell m j t < cell m j s := by unfold cell;omega
        exact ih w le_rfl (l.le.trans b) (fun _ => l.trans_le (Nat.le_of_lt_succ (p rfl)))
      exact (h.through _ l).extended d.edge le_rfl b
    | comp a q c r k =>
      obtain ⟨x,y,z⟩ := smaller q t b p
      exact (r x y z).comp (k t b p) a.wire q.wire c
    | replace _ l x => exact (x t b p).replace l
    | shift a q c r k =>
      obtain ⟨x,y,z⟩ := smaller q t b p
      exact (r x y z).shift (k t b p) a.wire q.wire c

theorem transmits (p : Edge m B s u i v j f) (b : cell m j s≤N) :
    Extended D B s u i v j f := h.transmit_aux _ p le_rfl b (fun _ => Nat.lt_succ_self _)

#print axioms transmits
end Higher
end GapStudy.Station
