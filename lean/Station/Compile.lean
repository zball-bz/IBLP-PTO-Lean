import Station.WalkUp

namespace GapStudy.Station
variable {m i j k n s t u v w x y z r a b c : ℕ} {f g h : Fn} {B : Book}

theorem Increasing.id_le (p : Increasing i j f) (l : x ≤ i) : x ≤ f x := by
  induction x with
  | zero => exact Nat.zero_le _
  | succ x ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (p.lt (Nat.lt_succ_self _) l))

theorem Increasing.size (p : Increasing i j f) : i≤j := (p.id_le le_rfl).trans_eq p.last

/-- Turn an arbitrary finite arrow derivation into literal reads.
The auxiliary bound concerns the target station, not the point number
in a diagram and not the depth of the derivation. -/
theorem compile_aux (l : j<n) (e : Edge m B s u i v j f) : Walk m B s u i v j f := by
  induction n generalizing s u i v j f with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ n ih =>
    have down {t a b c d p} (e : Edge m B t a b c d p) (r : a<c) (w : d<n+1) :
        Walk.Reach m B t a b c p := by
      intro x u
      have z := e.wire.lower u
      exact ih (by omega) (e.preceding r u e.wire.grade)
    induction e with
    | row e t v _ => exact .row ⟨e,t,v⟩
    | comp a b _ j k =>
      have q := j (b.wire.inc.size.trans_lt l)
      rcases b.wire.levels.eq_or_lt with rfl|v
      · exact q.outerH (k l)
      exact (q.outerV (k l) v (down b v l)).1
    | shift a b v j k =>
      have q := j (b.wire.inc.size.trans_lt l)
      exact (q.outerV (k l) v (down b v l)).2 rfl
    | replace _ u t => exact (t l).replace u

theorem Edge.walk (e : Edge m B s u i v j f) : Walk m B s u i v j f :=
  compile_aux (Nat.lt_succ_self _) e

#print axioms Edge.walk
end GapStudy.Station
