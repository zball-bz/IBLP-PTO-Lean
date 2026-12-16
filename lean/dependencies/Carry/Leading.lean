import Carry.PocketRank

/-! A free-game prefix, followed by a disjoint guarded game. The
first game remains available after every move in the second. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good)
open Ordinal
variable {r n m H b c u k i j x y z p l q t w v : ℕ} {D E F G : Scores}
  {f a : ℕ → ℕ} {P Q : ℕ × Scores}

structure Lead (r H t n m : ℕ) (D E : Scores) (f : ℕ → ℕ) : Prop where
  sub : Map r n m D E f
  gap : t<f 0
  front : Priority.Below r t (Cap.seed r H) E

theorem Lead.spend (h : Lead r H t n m D E f) (p : Kept r n D b F) :
    ∃ z G g, Kept r m E z G ∧ Lead r H t b z F G g := by
  induction p with
  | refl => exact ⟨_,_,_,.refl,h⟩
  | @step l A c u k p _ cu un kr v law ih =>
    obtain ⟨z,G,g,b,w⟩ := ih
    have i := Nat.le_of_lt_succ kr
    have j := w.sub.mono cu
    have y := w.sub.inside un
    have e := w.sub.fee cu un i v law
    refine ⟨_,_,_,.step b j y kr e.1 e.2,w.sub.next cu un i v law,?_,?_⟩
    · rw [head _ _ (by omega : 0<u)]
      exact w.gap
    intro d x y hi xy yn
    rw [keep j ((yn.trans w.gap).trans_le (w.sub.mono.monotone (Nat.zero_le _)))]
    exact w.front hi xy yn

theorem Lead.pass (h : Lead r H t n m D E f) (p : test r (b,F) (n,D)) :
    ∃ z G g, test r (z,G) (m,E) ∧ Lead r H t b z F G g := by
  obtain ⟨l,w,l'⟩ := p
  obtain ⟨z,G,g,p',a⟩ := h.spend w
  have d := a.sub.inside l'
  exact ⟨g b,G,g,⟨_,p',d⟩,a.sub.trim l'.le d.le le_rfl,a.gap,a.front⟩

theorem prefix_lower (a : Priority.Below r t (Cap.seed r H) E)
    (g : Good r m E) (tm : t<m) (p : Acc (step r) (m,E)) :
    Cap.rank false r H t < p.rank := by
  let y := (t,E)
  have d : step r y (m,E) := ⟨_,_,_,.refl,tm,rfl⟩
  have u : Acc (Priority.plays false false r) y := by rw [Priority.all_free];exact p.inv d
  have v := Priority.second (Cap.frame false r H t) (Priority.safe u) (Cap.seed_small ..)
    (g.trim tm.le).1 a
  exact (v.trans (Priority.first u _)).trans_lt
    ((Priority.shiftRank (Priority.all_free r) u (p.inv d)).trans_lt (p.rank_lt_of_rel d))

theorem Lead.avail (h : Lead r H t n m D E f) (p : Acc (step r) (m,E)) :
    Cap.rank false r H t < p.rank :=
  prefix_lower h.front h.sub.tgt ((h.gap.trans_le (h.sub.mono.monotone
    (Nat.zero_le n))).trans_le h.sub.stop) p

theorem monotone_start (a : Priority.Below r n (Cap.seed r H) E) (h : Good r n E) :
    Map r n n (Cap.seed r H) E id :=
  ⟨strictMono_id,le_rfl,Neighbour.cap_good ..,h,
    fun _ _ _ _ ir xy yn v => v.trans_le (a ir.le xy yn),
    fun _ _ xy yn => a le_rfl xy yn⟩

theorem fill (r H t n : ℕ) :
    ∃ z G g, test r (z,G) (start (H+2)) ∧ Lead r H t n z (Cap.seed r H) G g := by
  let f := fun x => t+1+x
  have s : StrictMono f := fun _ _ e => Nat.add_lt_add_left e _
  obtain ⟨D,j,_,l⟩ := Cap.simulate r H (f n) true
  rw [Priority.all_test] at j
  have e : Good r (f n) D := by
    obtain ⟨_,_,_,p,b,a⟩ := Relax.sub j
    change D=_ at a;rw [a]
    exact (Meter.good (Neighbour.good ..) p).trim b.le
  have a := (embeds (r:=r) (H:=H) (n:=n) s le_rfl).trans (monotone_start l e)
  exact ⟨_,_,_,j,a,show t<t+1+0 by omega,fun _ _ _ i xy z =>
    l i xy (z.trans (by unfold f;omega))⟩

#print axioms Lead.pass
#print axioms Lead.avail
#print axioms fill
end OneY.PairPTO.Window.Relax.Pocket
