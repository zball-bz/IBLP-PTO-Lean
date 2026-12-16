import Carry.Spread

namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good)
open Price (old liftPrice)
variable {r n m c u k i j x y p l q t : ℕ} {D E : Scores} {f : ℕ → ℕ}

theorem Map.next (h : Map r n m D E f) (cu : c<u) (un : u<n)
    (kr : k≤r) (v : p<D k c u) (legal : Legal r D k p c) :
    Map r (n+(u-c)) (m+(f u-f c)) (update r D c u k p)
      (update r E (f c) (f u) k (Pocket.fee f r k p)) (slide f c u) := by
  have s := h.mono
  have d := s cu
  have a := h.inside un
  have b := h.fee cu un kr v legal
  refine ⟨slide_mono s cu,?_,h.src.next cu un kr v,h.tgt.next d a kr b.1,?_,?_⟩
  · rw [tail_add s cu (by omega),Nat.add_sub_cancel];exact Nat.add_le_add_right h.stop _
  · intro i x y t ir xy yn w
    have tn := (h.src.next cu un kr v).1 ir.le xy yn
    have tx : t≤x := by omega
    rw [update,if_pos ir,Prices.copy] at w ⊢
    rcases Neighbour.rect xy cu un yn with yu|⟨z,l,rfl,rfl,zl,ln⟩|⟨z,rfl,cx,xu,cz,zn⟩
    · rw [Price.copy_internal yu] at w
      rw [head _ _ yu,head _ _ (xy.trans_lt yu),head _ _ (tx.trans_lt (xy.trans_lt yu)),
        Price.copy_internal (s yu)]
      exact h.read ir xy (yu.trans un) w
    · rw [(h.src.2.1 ir).copy_old cu zl ln] at w
      rw [tail s cu, tail s cu,(h.tgt.2.1 ir).copy_old d (s.monotone zl) (h.inside ln)]
      exact moveRead s cu (fun _ => h.read ir zl ln) w
    rw [Neighbour.seam cu cx xu cz] at w
    rw [head _ _ xu,tail s cu,Neighbour.seam d (s.monotone cx) (s xu) (s.monotone cz)]
    obtain ⟨⟨e,o⟩,g⟩ := (and_congr Nat.lt_min Iff.rfl).mp (Nat.lt_min.mp w)
    refine lt_min (lt_min ?_ ?_) (moveRead s cu (fun _ => h.read ir cz zn) g)
    · rw [head _ _ (tx.trans_lt xu)]
      unfold Prices.cap Pocket.fee at *
      split_ifs at e ⊢ <;> first | omega | exact s (by omega)
    · rw [head _ _ (tx.trans_lt xu)]
      exact h.read ir xu.le un o
  intro x y xy yn
  rcases Neighbour.rect xy cu un yn with yu|⟨z,l,rfl,rfl,zl,ln⟩|⟨z,rfl,cx,xu,cz,zn⟩
  · rw [head _ _ yu,head _ _ (xy.trans_lt yu),keep cu yu,keep d (s yu)]
    exact h.top xy (yu.trans un)
  · rw [tail s cu,tail s cu,Clock.oldTop cu kr zl,Clock.oldTop d kr (s.monotone zl)]
    exact h.top zl ln
  rw [head _ _ xu,tail s cu,update,update,if_neg (Nat.lt_irrefl r),if_neg (Nat.lt_irrefl r),Scores.copy,Scores.copy,
     Score.copy_cross cu cx xu cz,Score.copy_cross d (s.monotone cx) (s xu) (s.monotone cz),
     Score.seam,Score.seam,Score.updated_above kr,Score.updated_above kr]
  exact min_le_min (min_le_min (by unfold Score.cap Pocket.fee;split_ifs <;> omega)
    (h.top xu.le un)) (h.top cz zn)

#print axioms Map.next
end OneY.PairPTO.Window.Relax.Pocket
