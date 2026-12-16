import ReplayBlock.Extended

/-! A vertical arrow has to restrict to every earlier station,
including the newly inserted ones. The last arrow at the old
station supplies all such restrictions in its interval. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Tower (Warp)
variable {m u v w i j r s t x y z n l : ℕ} {D : Layout m} {B : Book} {f g : Fn}
  {a b c : Warp}

structure Restricted (D : Layout m) (B : Book) (u i v : ℕ) (f : Fn) : Prop where
  space : slack (D.cols B u) f (D.cols B v) i
  edges : ∀ x, x<D.cols B u i →
    Through m (D.dest B) (m+1) (D.level u) x (D.level v)
      (grow (D.cols B u) (D.cols B v) f x) (grow (D.cols B u) (D.cols B v) f)

theorem restriction (p : Wire m B s u i v j f) (b : cell m j s≤(B v).stop)
    (e : ∀ x, x < i → ∀ t, t≤m+1 → Extended D B t u x v (f x) f) :
    Restricted D B u i v f := by
  have limit (x) (l : x < i) : wall m (f x+1) ≤ (B v).stop :=
    (wall_mono (show f x+1≤j from p.lower l)).trans ((wall_lt _ _ _).le.trans b)
  constructor
  · intro x l
    rcases Nat.eq_zero_or_pos ((D.cols B u).inc x) with h|h
    · rw [h];exact Nat.zero_le _
    exact ((e x l _ le_rfl).extra rfl (limit _ l) h).1.le
  intro y h
  obtain ⟨x,t,l,a,rfl⟩ := (D.cols B u).locate h
  rw [grow_at a]
  rcases Nat.eq_zero_or_pos t with rfl|t
  · simp only [Nat.add_zero]
    exact fun s b => (e x l s b).edge
  exact ((e x l _ le_rfl).extra rfl (limit _ l) (t.trans_le a)).2 _ t a

theorem Chart.extended (h : Chart D B l) (e : Edge m B s u i v j f)
    (p : v≤l) (t : cell m j s≤(B v).stop) : Extended D B s u i v j f := by
  refine ⟨h.edges e p t,?_,?_⟩
  · rcases e.wire.levels.eq_or_lt with rfl|d
    · exact slackH e.wire _
    intro x q
    rcases Nat.eq_zero_or_pos ((D.cols B u).inc x) with w|w
    · rw [w];exact Nat.zero_le _
    have b := (wall_mono (m:=m) (show f x+1≤j from e.wire.lower q)).trans
      ((wall_lt _ _ _).le.trans t)
    exact (h.extra p (e.preceding d q le_rfl) b w).1.le
  rintro rfl
  exact h.extra p e

namespace Higher
variable (h : Higher D B v)
local notation "N" => (Page.stop (B v))
local notation "V" => D.cols B v
local notation "U" => D.cols B u
local notation "E" => D.dest B
include h

theorem before_live (l : u<v) (e : Live m B s u i) :
    Live m E s (D.level u) ((U) i) := by
  rw [Live,h.here.stop u l.le]
  refine ⟨?_,?_⟩
  · rw [←span_peak]
    exact inc_scaled _ _ e.1
  intro b
  refine (wall_mono ((U).lt (Nat.lt_succ_self i))).trans_lt ?_
  rw [←span_wall]
  exact inc_scaled _ _ (e.2 b)

theorem lifted (z : Direct m B s u i v j f) (l : u<v)
    (b : cell m j s≤N) (p : Restricted D B u i v f) :
    Direct m E s (D.level u) ((U) i) (D.level v) ((V) j) (grow U V f) := by
  have e := D.level_mono l
  refine ⟨⟨z.wire.grade,grow_inc z.wire.inc p.space,e.le,fun t => (e.ne t).elim,
    fun _ => ⟨?_,h.before_live l (z.wire.vert l).2⟩⟩,?_,fun _ => p.edges⟩
  · have t := grow_base (D.cols B u) (D.cols B v) f 0
    rwa [(U).zero,z.wire.earlier l,(V).zero] at t
  rw [Visible,if_neg e.ne]
  exact h.projected z b l p.space

#print axioms lifted
end Higher
end GapStudy.Station
