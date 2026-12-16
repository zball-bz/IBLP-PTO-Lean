import YNext.LeafBookSpare

namespace YNext.TreeBook.Table.Ledger
open OmegaY
open OmegaY.PTO (Table Word Price old old_lt old_ge old_strict old_cut Stem stem_bump bump_degree bump_coeff_same)
open OmegaY.PTO.Table hiding Ledger Start InBand ticket_complete
open Row (bump)
open scoped Classical
noncomputable section
variable {F G : Frame} {K r n k i x y z a c u L : ℕ} {M : Table K} {j l b : Fin K}
  {s t H : Word K} {D : Ledger F r n M} {E : Ledger G r n M}
variable {S T V m p q : ℕ} {g h : ℕ→Row} {U : Row} {t₀ : Fin F.width} {w₀ : Fin G.width}

structure Cache (D : Ledger F r n M) (S : ℕ) (g : ℕ→Row) (k c : ℕ) (H : Word K)
    (j : Fin K) where
  packet : D.Packet S (g (H j)) (D.T k j (Word.head j H) c)
  first : ℕ
  second : ℕ
  extra : Bundle F K r (g (H j-1)) (D.T k j (Word.head j H) c).val first second packet.U
  low : second<packet.X

theorem Foreign.reserve (v : Rig D S m g) (a : D.Foreign k c H j)
    (pay : Payment r n M c u k H) :
    ∃ G S' g', ∃ E : Ledger G r n M,
      Travel K F G ∧ E.Rig S' m g' ∧ E.Foreign k c H j ∧ Nonempty (E.Cache S' g' k c H j) := by
  let x := H j
  let y := H j-1
  have l : y<x := Nat.sub_lt a.last.1.1 (Nat.zero_lt_succ _)
  have h := D.used_head pay j
  obtain ⟨A⟩ := v.pack h
  obtain ⟨B,⟨w⟩⟩ := activate v.room.strict A.setup.tech
  let D₁ := v.disc.push w.change
  let S₁ := old A.X A.Y S
  let g₁ := D.agedPrice g w
  have v₁ : D₁.Rig S₁ m g₁ := v.carry w A.stop (v.gear h.1).above
  have a₁ : D₁.Foreign k c H j := v.disc.preserved w.change a
  have h₁ := D₁.used_head pay j
  obtain ⟨A₁,u₁,x₁,e₁,f₁,t₁⟩ := Packet.stretch v h A w l
  obtain ⟨C,⟨z⟩⟩ := activate v₁.room.strict A₁.setup.tech
  let D₂ := v₁.disc.push z.change
  let S₂ := old A₁.X A₁.Y S₁
  let g₂ := D₁.agedPrice g₁ z
  have v₂ : D₂.Rig S₂ m g₂ := v₁.carry z A₁.stop (v₁.gear h₁.1).above
  have a₂ : D₂.Foreign k c H j := v₁.disc.preserved z.change a₁
  obtain ⟨A₂,u₂,x₂,e₂,f₂,_⟩ := Packet.stretch v₁ h₁ A₁ z l
  have q : A.Y<A₁.Y := x₁.symm.trans_lt A₁.setup.right
  have g₀ : g₂ y=g y := (Packet.fixed_price v₁ h₁ A₁ z l.le).trans
    (Packet.fixed_price v h A w l.le)
  have w₀ : (D₂.T k j (Word.head j H) c).val=(D.T k j (Word.head j H) c).val := e₂.trans e₁
  refine ⟨C,S₂,g₂,D₂,.thenDo (.step w) (.step z),v₂,a₂,⟨A₂,A.X,A.Y,?_,q.trans_eq x₂.symm⟩⟩
  change Bundle C K r (g₂ y) _ _ _ A₂.U
  rw [g₀,w₀,u₂,u₁]
  refine ⟨A.setup.left,A.setup.right,A.setup.band,?_,?_,?_⟩
  · exact (z.left_edge (A.setup.right.trans q)).mpr f₁
  · change (D₁.T k j (Word.head j H) c).val=(D.T k j (Word.head j H) c).val at e₁
    rw [u₁,x₁,e₁] at f₂
    exact f₂
  exact (z.left_edge q).mpr t₁

#print axioms Foreign.reserve
end
end YNext.TreeBook.Table.Ledger
