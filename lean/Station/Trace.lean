import Station.Rebase

namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m s t i j x y u v n l k r : ℕ} {X Y Z : Diagram} {B E : Book}
namespace Trail
variable (h : Trail m B X u n)
include h

theorem old_end (l : v<u) : Under X ((B v).atN (B v).stop) ((B u).atN 0) := by
  have t : ∀ j, v+1≤j → j≤u → Under X ((B v).atN (B v).stop) ((B j).atN 0) := by
    intro j e
    induction e with
    | refl => intro _; rw [h.join _ l];exact .refl
    | @step j p ih =>
      intro e
      have a := (h.before e).path.track
      rw [←h.join _ e]
      exact (ih (by omega)).trans (a.between (Nat.zero_le _) le_rfl)
  exact t _ l le_rfl

theorem old_le (l : v<u) : (B v).atN (B v).stop ≤ (B u).atN 0 := (h.old_end l).le

theorem old_lt (l : v<u) (p : i<(B v).stop) : (B v).atN i < (B u).atN 0 :=
  ((h.before l).path.track.strict p le_rfl).trans_le (h.old_le l)

theorem under (l : v<u) (p : i≤(B v).stop) (t : j≤n) :
    Under X ((B v).atN i) ((B u).atN j) :=
  (((h.before l).path.track.between p le_rfl).trans (h.old_end l)).trans
    (h.track.between (Nat.zero_le _) t)

theorem below (l : v<u) (p : i≤(B v).stop) (t : j≤n) : (B v).atN i ≤ (B u).atN j :=
  (h.under l p t).le

theorem position {a : Mark m} (p : Earlier a (key m B u i)) (e : top m i ≤ n) :
    (B a.level).atN (top m a.column) < (B u).atN (cell m i 0) := by
  have d := at_coord p
  have c := (cell_mono le_rfl (Nat.zero_le m)).trans e
  rcases d.2 with ⟨l,b⟩|⟨l,b⟩
  · exact (h.old_lt l (Nat.lt_of_succ_lt b)).trans_le (h.track.le (Nat.zero_le _) c)
  rw [l]
  exact h.track.strict ((slot_lt b (Nat.le_succ m)).trans (wall_lt ..)) c

theorem move (p : Front B E u k) (a : top m 1 ≤ k) (e : k ≤ n)
    (r : SameRows X Y ((B u).atN k)) (s : Path D Y) : Trail m E Y u k := by
  refine ⟨s,?_,?_,?_⟩
  · intro v b
    rcases b.eq_or_lt with rfl|t
    · rw [endAt,if_pos rfl]
      exact h.final.move p a e r
    rw [endAt,if_neg t.ne,←p.old _ t]
    exact (h.before t).move (p.back t _) (h.before t).profile.long le_rfl
      (r.low (h.below t le_rfl e))
  · intro v t
    rw [←p.old _ t,h.join _ t]
    rcases Nat.eq_or_lt_of_le (show v+1≤u from t) with e|l
    · rw [e]
      exact p.addr _ (Nat.zero_le _)
    rw [p.old _ l]
  intro v t
  rw [←p.old _ t]
  exact h.closed _ t

theorem trim (a : top m 1 ≤ k) (e : k ≤ n) : Trail m B X u k :=
  h.move (.refl _ _ _) a e (.refl (h.final.path.le e)) h.std

theorem end_room : (B u).atN n ≤ X.length := h.final.path.limit

theorem slice (a : top m 1 ≤ k) (e : k ≤ n) :
    Trail m B (X.take ((B u).atN k)) u k :=
  h.move (.refl _ _ _) a e (SameRows.take (h.final.path.le e))
    (h.std.trans (Path.ofPrefix (List.take_prefix _ _)))

theorem support (p : i ≤ n) : (B u).atN i ≤ X.length := h.final.path.le p

theorem belowOld (d : v≤u) (l : i≤endAt B u n v) :
    (B v).atN i ≤ (B u).atN n := by
  rcases d.eq_or_lt with rfl|d
  · rw [endAt,if_pos rfl] at l
    exact h.track.le l le_rfl
  rw [endAt,if_neg d.ne] at l
  exact h.below d l le_rfl

theorem display (d : v≤u) (l : i≤endAt B u n v) (t : top m 1 ≤ i) :
    Trail m B X v i := (h.drop d).trim t l

theorem earlier (p : Inside m B u i v j) (e : top m i≤n) :
    Trail m B X v (top m j) := by
  apply h.display p.level _ (top_mono p.1)
  rcases p.2 with ⟨l,b⟩|⟨rfl,b⟩
  · rw [endAt,if_neg l.ne]
    exact (Nat.lt_of_succ_lt b).le
  rw [endAt,if_pos rfl]
  exact (top_mono b.le).trans e

theorem meet (l : v<u) (p : i≤(B v).stop) (t : j≤n) (k : 0<j) :
    (B v).atN i < (B u).atN j := (h.below l p (Nat.zero_le _)).trans_lt (h.track.strict k t)

end Trail
end GapStudy.Station
