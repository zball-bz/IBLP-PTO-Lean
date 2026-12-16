import YNext.HighMove
import YNext.Read

/-! Removing the partial work column and reinstating a finite
1-Y mountain costs no approximation at any displayed address. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}


structure Agrees (P R : Profile) (n : ℕ) : Prop where
  ht : ∀ j, j<n → P.height j=R.height j
  low : ∀ j, j<n → ∀ t, P.low t j=R.low t j
  high : ∀ j, j<n → ∀ t, P.high t j=R.high t j

theorem Full.relabel (w : Full X P F b n) (a : Agrees P R n)
    (lt : ∀ i j t, j<n → P.high t j=some i → i<j) :
    Full X R F b n := by
  have z : ∀ j, j<n → R.endAt b j=P.endAt b j := by
    intro j l;rw [Profile.endAt,Profile.endAt,a.ht _ l]
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro j l;rw [z _ l];exact w.col l
  · intro j l;rw [z _ l];exact w.lim l
  · intro i j l u;rw [z _ (l.trans u)];exact w.sep l u
  · intro j i l v q
    rw [z _ l] at v
    rw [←a.ht _ l] at q
    rcases w.clear l v q with h|h|⟨x,t,c,k,e,f⟩
    · exact .inl h
    · exact .inr (.inl h)
    refine .inr (.inr ⟨x,t,c,?_,?_,f⟩)
    · rwa [←a.ht _ (c.trans l)]
    rwa [z _ (c.trans l)]
  · intro i j t l q e
    rw [z _ l] at q
    rw [←a.low _ l] at e
    exact w.low l q e
  intro i j t l u q e
  rw [z _ l,←a.ht _ l] at q
  rw [←a.high _ l] at e
  unfold Upper
  rw [←a.ht _ l,←a.ht _ ((lt _ _ _ l e).trans l)]
  exact w.high l u q e

namespace Plan
variable {p : Plan}

theorem Window.finish (w : Window p X F R G b) :
    Full (expand X b) R G p.cap (p.edge b) := by
  have v : ∀ j, j<p.edge b → p.atStep R b j=R.endAt p.cap j :=
    fun _ l => p.span_left l
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro j l
    rw [←v j l];exact w.sheet.col (Nat.lt_succ_of_lt l)
  · intro j l
    rw [←v j l];exact w.sheet.lim (Nat.lt_succ_of_lt l)
  · intro i j l u
    rw [←v i (l.trans u)]
    exact w.sheet.sep l (Nat.lt_succ_of_lt u)
  · intro j i l q h
    rw [←v j l] at q
    exact w.sheet.clear (Nat.lt_succ_of_lt l) q h
  · intro i j t l q h
    rw [←v j l] at q
    exact w.sheet.low (Nat.lt_succ_of_lt l) q h
  intro i j t l u q h
  rw [←v j l] at q
  exact w.sheet.high (Nat.lt_succ_of_lt l) u q h

theorem process (s : Full X p.old F p.cap (p.last+1))
    (valid : Path D X) (rules : Rules p R) (b : ℕ) :
    ∃ Y G, Path D Y ∧ Full Y R G p.cap (p.edge b) ∧ Descent Y X := by
  obtain ⟨Z,h,a⟩ := p.clip s valid
  obtain ⟨G,v⟩ := windows a rules b
  have pos := a.positive
  have len := (a.stage 0).ne
  have e : fs Z b=expand Z b := by rw [fs,if_neg pos.ne']
  exact ⟨fs Z b,G,a.valid.trans (fs_path (sound030.ofPath a.valid) _),by rw [e];exact v.finish,
    Chart.control_descent valid h (List.ne_nil_of_length_pos len) _⟩

end Plan

#print axioms Plan.process
end YNext.Band
