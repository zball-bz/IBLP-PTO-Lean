import Capacity.Table
import Refutation.Obstruction

/-! No transfer or correctness postulate. Every first-order numerical
formula is evaluated in the ordinary natural numbers coordinate by coordinate. -/
namespace GapStudy.Refutation.Ledger
open Scale ThreeSort ThreeSort.Arithmetic
variable {C : Scale} (L : Ledger C) {x y : C.Seq}

def sample (a : L.Names x) (i : ℕ) : Env ordinary :=
  ⟨fun j => a.n j i,fun _ _ => False,fun _ _ => False⟩

@[simp] theorem sample_move (a : L.Names x) (f : C.Arrow x y) (i : ℕ) :
    L.sample (L.view.move f a) i = L.sample a (f.ix i) := rfl

@[simp] theorem sample_number (a : L.Names x) (z : L.view.N.D x) (i : ℕ) :
    L.sample (a.number z) i = (L.sample a i).bind .num (z i) := by
  change Env.mk (M:=ordinary) (L.row (a.number z) i).n _ _ = _
  rw [L.row_number]
  rfl

theorem numerical (p : Low) (h : Pure p) (a : L.Names x) :
    L.view.low L.view.upper a p ↔ Late (fun i => p.eval (L.sample a i)) := by
  induction p generalizing x a with
  | eq | rel => exact Iff.rfl
  | mem | elem => exact h.elim
  | and p q ip iq =>
    rw [Worlds.low,ip h.1,iq h.2]
    exact ⟨fun e => e.1.and e.2,fun e => ⟨Late.one e,Late.two e⟩⟩
  | neg p ih =>
    rw [Worlds.low]
    have u := C.late_neg x (fun i => p.eval (L.sample a i))
    simp only [Low.eval,ih h,sample_move]
    exact u.symm
  | all k p ih =>
    cases k with
    | real => exact h.elim
    | num =>
      constructor
      · intro e
        by_contra d
        obtain ⟨k,g,b⟩ := cofinal d
        let f := C.sub x k g
        have u (i) : ∃ z : ℕ, ¬p.eval ((L.sample a (k i)).bind .num z) :=
          not_forall.mp (b i)
        choose z t using u
        obtain ⟨n,l⟩ := (ih h _).mp (e f z)
        have c : p.eval (L.sample ((L.view.move f a).number z) n) := l n le_rfl
        rw [L.sample_number,L.sample_move] at c
        exact t n c
      intro e y f z
      apply (ih h _).mpr
      obtain ⟨n,u⟩ := e
      refine ⟨n,fun i b => ?_⟩
      change p.eval (L.sample ((L.view.move f a).number z) i)
      rw [L.sample_number,L.sample_move]
      exact u _ (b.trans (f.le i)) (z i)

theorem natural : L.view.Natural :=
  fun p h _ a => (L.numerical p h.1 a).mpr ⟨0,fun _ _ => h.2 _⟩

#print axioms natural
end GapStudy.Refutation.Ledger
