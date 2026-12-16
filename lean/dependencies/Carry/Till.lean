import Carry.MapCopy

/-! A guarded table is stored to the right of a head. Only the
head has to see every stored point on the public band. Internal
copies can use any band without changing this condition. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good)
open Price (old liftPrice)
variable {r n m b c u k i j x y z p l q t w v : ℕ} {D E F G : Scores}
  {f g : ℕ → ℕ} {P Q : ℕ × Scores}

structure Till (r m : ℕ) (E : Scores) (t w : ℕ) (P : ℕ × Scores) (f : ℕ → ℕ) : Prop where
  fits : Map r P.1 m P.2 E f
  lo : t<f 0
  hi : f P.1≤w
  stop : w≤m
  edge : ∀ ⦃x⦄, x<P.1 → 0<E r t (f x)

def Fund (r m : ℕ) (E : Scores) (t w : ℕ) (P : ℕ × Scores) :=
  ∃ f, Till r m E t w P f

theorem Till.before (h : Till r m E t w P f) : t<w :=
  (h.lo.trans_le (h.fits.mono.monotone (Nat.zero_le _))).trans_le h.hi

theorem Till.inside (h : Till r m E t w P f) (x : ℕ) : t<f x :=
  h.lo.trans_le (h.fits.mono.monotone (Nat.zero_le x))

theorem Till.map (h : Till r m E t w P f) (b : Map r m z E F g) :
    Till r z F (g t) (g w) P (g ∘ f) :=
  ⟨h.fits.trans b,b.mono h.lo,b.mono.monotone h.hi,(b.mono.monotone h.stop).trans b.stop,
    fun x xn => (h.edge xn).trans_le (b.top (h.inside x).le (h.fits.inside xn))⟩

theorem Fund.map (h : Fund r m E t w P) (b : Map r m z E F g) :
    Fund r z F (g t) (g w) P := by
  obtain ⟨f,h⟩ := h;exact ⟨_,h.map b⟩

theorem Till.next (h : Till r m E t w (n,D) f) (cu : c<u) (un : u<n) (kr : k≤r)
    (pays : p<D k c u) (legal : Legal r D k p c) :
    Till r (m+(f u-f c)) (update r E (f c) (f u) k (fee f r k p)) t (old (f c) (f u) w)
       (n+(u-c),update r D c u k p) (slide f c u) := by
  have a := h.fits
  have cu' := a.mono cu
  have o := Clock.monotone (f c) (f u)
  have wn : f n≤w := h.hi
  have wm : w≤m := h.stop
  have z := h.inside c
  refine ⟨a.next cu un kr pays legal,by rw [head _ _ (by omega : 0<u)];exact h.lo,?_,?_,?_⟩
  · change slide f c u (n+(u-c))≤_
    rw [←Price.old_of_ge (cu.trans un).le (u:=u),tail a.mono cu]
    exact o.monotone wn
  · exact (o.monotone wm).trans (by unfold old;split <;> omega)
  intro x xn
  change x<n+(u-c) at xn
  by_cases l : x<u
  · rw [head _ _ l,keep cu' (a.mono l)]
    exact h.edge (l.trans un)
  obtain ⟨y,yn,rfl⟩ := (Neighbour.splitPoint cu un xn).resolve_left (by omega)
  rw [tail a.mono cu,←Price.old_of_lt z (u:=f u),Clock.oldTop cu' kr (h.inside y).le]
  exact h.edge yn

theorem Till.run (h : Till r m E t w (n,D) f) (q : Kept r n D b F) :
    ∃ z G g s, Kept r m E z G ∧ Map r m z E G g ∧ (∀ x, x≤t → g x=x) ∧
      Till r z G t (g w) (b,F) s := by
  induction q with
  | refl =>
    exact ⟨_,_,id,_,.refl,.identity h.fits.tgt,fun _ _ => rfl,h⟩
  | @step l A c u k p _ cu un kr v law ih =>
    obtain ⟨z,G,g,s,a,e,b,d⟩ := ih
    have i := Nat.le_of_lt_succ kr
    have j := d.fits.mono cu
    have y := d.fits.inside un
    have r0 := d.fits.fee cu un i v law
    refine ⟨_,_,old (s c) (s u) ∘ g,_,.step a j y kr r0.1 r0.2,
      e.trans (raw d.fits.tgt j y i r0.1),?_,d.next cu un i v law⟩
    intro x xt
    rw [Function.comp_apply,b x xt,Price.old_of_lt (xt.trans_lt (d.inside c))]

#print axioms Till.run
end OneY.PairPTO.Window.Relax.Pocket
