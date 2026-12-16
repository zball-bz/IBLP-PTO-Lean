import PanelOne.Equal

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
open IBLP.WF030

theorem prev_std (k i : ℕ) : prev genuine k i=(blockAt k).prev i := by
  have z : copies genuine k=(blockAt k).m := rfl
  rw [prev,z]
  split
  · next g => rw [Block.prev,show (blockAt k).m=0 from g,IBLP.site];rfl
  next e =>
  have h : 0<(blockAt k).m := Nat.pos_of_ne_zero e
  rw [φ_std,pair_std,sub_std]
  let Y := (blockAt k).X
  simp only [Block.φ,blockAt,Nat.unpair_pair]
  change IBLP.site Y ((blockAt k).m-1+1) i=IBLP.site Y (blockAt k).m i
  rw [Nat.sub_add_cancel h]

theorem middle (A : World) : ∀ k s i, Gate A k s → on A s i →
    base A k ≤ i → i<P A k → φ A k i=prev A k (change A k i) := by
  apply Arith.transfer (P:=fun A => ∀ k s i, Gate A k s → on A s i →
    base A k ≤ i → i<P A k → φ A k i=prev A k (change A k i))
  · route_form
  intro k s i d a l h
  rw [le_std,base_std] at l
  rw [lt_std,P_std] at h
  rw [φ_std,prev_std,change_std]
  exact (real_block d).middle l h (List.mem_of_mem_take (real_sends d a l h))


theorem site_eq (a : Literal A r) (g : Gate A (block A s r n) s)
    (m : on A s i) (l : minPt A r ≤ i) (h : i<pivot A r) :
    φ A (block A s r n) i=prev A (block A s r n) (mate A s r i) := by
  rw [middle A _ _ _ g m (by rw [blockBase a];exact l) (by rw [blockP a];exact h),
    block_const _ _ _ n 0]
  rfl

theorem mate_strict (A : World) : ∀ s r i j, Reach A (append A (raw A s) r) →
    Literal A r → CanSend A r i → CanSend A r j → i<j → mate A s r i<mate A s r j := by
  apply Arith.transfer (P:=fun A => ∀ s r i j, Reach A (append A (raw A s) r) →
    Literal A r → CanSend A r i → CanSend A r j → i<j → mate A s r i<mate A s r j)
  · route_form
  intro s r i j d a b c l
  rw [lt_std] at l
  rw [lt_std,mate_std,mate_std]
  rw [append_std,reach_lit] at d
  have v := (sound030.ofPath d.path).rows
  have p := v _ (Nat.succ_pos (History.diagram (raw genuine s)).length)
    (by rw [List.length_append,List.length_singleton])
  rw [lastIn] at p
  rw [Literal,writeLine_std] at a
  exact p.apStrict ((canSend_std _ _).mp (by rw [a];exact b))
    ((canSend_std _ _).mp (by rw [a];exact c)) l


theorem Stem.before (a : Stem A s) (m : on A s i) (b : on A s j) (l : i<j) :
    ∃ k, edge A s i k ∧ k≤j := by
  obtain ⟨k,h⟩ := Stem.nextPoint _ s i a m (l.trans_le (a.max _ b))
  exact ⟨k,h,a.between h b l⟩

theorem Previous.rayHead (v : Previous A s r n t) (g : edge A s i j) (p : Ray A s j j z) :
    ∃ y, edge A t (prev A (block A s r n) i) y ∧
      Ray A t y y (prev A (block A s r n) z) := by
  rcases v with ⟨rfl,rfl⟩|⟨h,rfl,u⟩
  · rw [prev_zero,prev_zero];exact ⟨_,g,p⟩
  rw [prev_next,prev_next]
  exact ⟨_,u.partAfter g,u.atFirst p⟩

#print axioms site_eq
#print axioms mate_strict

end
end GapStudy.ThreeSort.Local.Arith.Moves
