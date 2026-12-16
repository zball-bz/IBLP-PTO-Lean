import YNext.Clip

/-! Keep the prefix of the next (incomplete) copy. Its physical
addresses supply exactly the part lent to the following column. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

namespace Plan
variable {p : Plan}

structure Window (p : Plan) (X : Diagram) (F : ℕ→ℕ→ℕ) (R : Profile)
    (G : ℕ→ℕ→ℕ) (b : ℕ) : Prop where
  sheet : Sheet (expand X b) R G p.cap (p.edge b+1) (p.atStep R b)
  fixed : ∀ j, j<p.src → G j=F j
  first : G 0=F 0
  last : ∀ i, i≤p.stop p.last → G (p.edge b) (p.stretch b p.last i)=site X b (F p.last i)

namespace Input
variable (a : Input p X F) (r : Rules p R)
include a

theorem base : Sheet (expand X 0) p.old F p.cap (p.last+1) p.stop := by
  rw [expand_zero]
  refine a.sheet.crop (List.dropLast_prefix _) le_rfl (fun _ _ => le_rfl) ?_
    (fun _ _ _ _ e => (p.support e).2.le)
  intro j l
  rw [List.length_dropLast]
  have := a.live (Nat.le_of_lt_succ l) (i:=p.stop j) le_rfl
  omega

include r

theorem start_clear (l : j≤p.last) (u : i≤p.stop j) (h : free (R.height j) i) :
    Quiet (expand X 0) R F p.cap j (F j i) := by
  have f : free (p.old.height j) i := by
    rcases l.eq_or_lt with e|e
    · subst j
      cases v : p.upper with
      | false =>
        have z := r.end_low v 0
        rw [p.edge_0] at z
        rw [z] at h
        rw [p.stop_last,p.lower_end v] at u
        have b := B_le (p.small_pay v).1
        exact ⟨h.1,.inl (h.2.resolve_right (by omega))⟩
      | true =>
        have z := r.height (le_refl p.last) (fun _ => v) 0
        rw [p.initial,p.inc_zero,Nat.add_zero] at z
        rw [z] at h
        exact h
    rw [r.before e] at h;exact h
  rcases a.base.clear (Nat.lt_succ_of_le l) u f with w|w|⟨v,t,b,s,q,e⟩
  · exact .inl w
  · exact .inr (.inl w)
  have lt := b.trans_le l
  right;right
  refine ⟨v,t,b,?_,?_,e⟩
  · rw [r.before lt];exact s
  rw [r.same lt];exact q

theorem start_high (l : j≤p.last) (u : t<p.cap) (e : R.high t j=some i)
    (h : H (R.height j+1)+t≤p.atStep R 0 j) :
    Upper (expand X 0) R F i j t := by
  have y : j=p.last → p.upper=true ∧ t<p.slot := by
    intro eq
    subst j
    rw [←p.edge_0] at h
    exact r.high_last h
  rw [r.high0 l y] at e
  have b : R.height j=p.L.height j := by
    have v := r.height l (fun q => (y q).1) 0
    rwa [p.initial,p.inc_zero,Nat.add_zero] at v
  have z : i<p.last := ((p.U.row t).parent_left (show (p.U.row t).parent j=some i from e)).trans_le l
  unfold Upper
  rw [b,r.before z]
  exact a.base.high (Nat.lt_succ_of_le l) u (p.high_ok u.le y) e

theorem initial : Window p X F R F 0 := by
  have s : Sheet (expand X 0) R F p.cap (p.last+1) p.stop := by
    refine ⟨a.base.toLines,?_,?_,?_⟩
    · intro j i l u h
      exact a.start_clear r (Nat.le_of_lt_succ l) u h
    · intro i j t l q h
      have k : j=p.last → p.upper=true ∨ t<p.slot := by
        intro e
        subst j
        rw [p.stop_last] at q
        exact p.prefix_low q
      rw [r.low0 (Nat.le_of_lt_succ l) k] at h
      exact a.base.low l q h
    intro i j t l u q h
    exact a.start_high r (Nat.le_of_lt_succ l) u h
      (by rw [atStep,r.first _ (Nat.le_of_lt_succ l)];exact q)
  refine ⟨?_,fun _ _ => rfl,rfl,?_⟩
  · have e : ∀ j, j<p.last+1 → p.atStep R 0 j=p.stop j :=
      fun j l => r.first _ (Nat.le_of_lt_succ l)
    rw [p.edge_0]
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
    · intro j l;rw [e j l];exact s.col l
    · intro j l;rw [e j l];exact s.lim l
    · intro i j l q;rw [e _ (l.trans q)];exact s.sep l q
    · intro j i l q a;rw [e _ l] at q;exact s.clear l q a
    · intro i j t l q a;rw [e _ l] at q;exact s.low l q a
    intro i j t l u q a;rw [e _ l] at q;exact s.high l u q a
  intro i _
  rw [p.edge_0,p.no_inc (p.inc_zero _)]
  rfl

end Input
end Plan
end YNext.Band
