import PanelGrow.Chain

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem Agrees.refl (A : World) (s n : A.N) : Agrees A s s n :=
  ⟨fun _ _ _ => rfl,fun _ _ => Identical.refl ..⟩
theorem Agrees.trans (a : Agrees A s t n) (b : Agrees A t u n) :
    Agrees A s u n :=
  ⟨fun _ p l => (a.rows _ p l).trans (b.rows _ p l),
    fun _ l => (a.before _ l).trans (b.before _ l)⟩

theorem chain_length (a : Canonical A (raw A s)) (x i : A.N) :
    size A (raw A (chain A s x i))=size A (raw A s)+i := (chain_data _ _ _ _ a).2
theorem chain_at (a : Canonical A (raw A s)) (x i : A.N) : nxt A (chain A s x i)=nxt A s+i := by
  rw [nxt,nxt,chain_length a,add_right_comm]
theorem chain_step (a : Canonical A (raw A s)) (x i : A.N) :
    chain A s x (i+1)=shortStep A (chain A s x i) (laterRow A s x i) := by
  rw [chain_next,chain_at a]

theorem chain_writes (a : Canonical A (raw A s)) (x i : A.N) :
    let r := laterRow A s x i
    let t := chain A s x i
    Written A t (pile A t r) (slot A t (pivot A r)) 0
      (activeBit A t (center A r)) (center A r) (chain A s x (i+1)) := by
  dsimp only
  rw [chain_step a]
  exact loose_write (chain_data _ _ _ _ a).1 _

theorem chain_address (a : Canonical A (raw A s)) (x i : A.N) :
    tip A (chain A s x (i+1))=nxt A s+i := (chain_writes a x i).endAt.trans (chain_at a ..)

theorem chain_agrees (A : World) (s x i j : A.N) :
    normalize A (raw A s)=raw A s → i≤j →
      Agrees A (chain A s x i) (chain A s x j) (nxt A s+i) := by
  refine strong3 (F:=fun A s x i j => normalize A (raw A s)=raw A s → i≤j →
      Agrees A (chain A s x i) (chain A s x j) (nxt A s+i))
    (by intros;route_form) A s x i ?_ j
  intro j ih a l
  rcases l.eq_or_lt with eq|l
  · rw [eq];exact Agrees.refl ..
  obtain ⟨j,rfl⟩ := pred_exists A j ((zero_bound _ _).trans_lt l).ne'
  rw [←add_one] at l ⊢
  have z := lt_succ.mp l
  have h := ih _ (succ_gt j) a z
  have g := (chain_writes a x j).early
  rw [chain_at a] at g
  exact h.trans (g.through (add_le_add_right z _))

theorem chain_base (a : Canonical A (raw A s)) (x j : A.N) :
    Agrees A s (chain A s x j) (nxt A s) := by
  have h := chain_agrees A s x _ j a (zero_bound _ _)
  rwa [chain_zero,add_zero] at h

theorem chain_query (a : Canonical A (raw A s)) (h : i<j) :
    Identical A (chain A s x (i+1)) (chain A s x j) (nxt A s+i) :=
  (chain_agrees A s x _ j a (succ_le.mpr h)).before _
    (add_lt_add_right (lt_succ.mpr le_rfl) _)

theorem chain_line (a : Canonical A (raw A s)) (x i : A.N) :
    raw A (chain A s x (i+1))=pile A (chain A s x i) (laterRow A s x i) :=
  (chain_writes a x i).rows

theorem chain_table (A : World) (s x i : A.N) :
    initial A (raw A s) x →
      size A (raw A s)+i≤size A x →
      raw A (chain A s x i)=take A x (size A (raw A s)+i) := by
  refine strong2 (F:=fun A s x i => initial A (raw A s) x →
      size A (raw A s)+i≤size A x →
      raw A (chain A s x i)=take A x (size A (raw A s)+i))
    (by intros;route_form) A s x ?_ i
  intro i ih a l
  have h := (initial_facts _ _ _ a).1
  rcases zero_or_next i with rfl|⟨i,rfl⟩
  · rw [chain_zero,add_zero];exact Eq.symm a
  rw [←add_one,←add_assoc] at l ⊢
  have k := succ_le.mp l
  have b := ih _ (succ_gt i) a k.le
  have p := take_initial A x (size A (raw A s)+i)
  rw [←b] at p
  have y := one_step_raw A _ _ p ((chain_length h x i).trans_lt k)
  rw [chain_line h,pile,laterRow,←chain_at h,←chain_length h x i]
  exact y


theorem scene_prefix (h : Scene A s x n) (l : i≤n) :
    initial A (raw A (chain A s x i)) x := by
  rw [chain_table A s x i h.1 ((add_le_add_right l _).trans h.2.1)]
  exact take_initial ..

theorem scene_reach (h : Scene A s x n) (l : i≤n) :
    Reach A (raw A (chain A s x i)) := by
  rw [chain_table A s x i h.1 ((add_le_add_right l _).trans h.2.1)]
  exact reach_take _ _ _ h.2.2

theorem scene_closed (h : Scene A s x n) (b : size A (raw A s)+n=size A x) :
    raw A (chain A s x n)=x := by
  rw [chain_table A s x n h.1 h.2.1,b,take_size _ _ h.2.2.canonical]

#print axioms chain_agrees
#print axioms chain_table
#print axioms scene_closed

end
end GapStudy.ThreeSort.Local.Arith.Moves
