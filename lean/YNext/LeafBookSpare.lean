import YNext.LeafBookMain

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

/-! A private cut immediately supplies an additional earlier
endpoint. Its unchanged old head retains the high-band path. -/
theorem used_head (D : Ledger F r n M) (v : Payment r n M c u k H) (j : Fin K) :
    D.Uses (H j) (D.T k j (Word.head j H) c) :=
  ⟨(v.fits.2 j).trans_lt (v.cu.trans v.un),.inr
    ⟨k,j,Word.head j H,c,v.kr,D.ticket v.kr (v.prefix_ticket j),Word.head_early _ le_rfl,rfl⟩⟩

theorem origin_of_push (d : D.Disciplined) (v : Stroke F G K p q U) :
    Origin D (d.push v.change) p q := by
  rintro z ⟨i,a,t,rfl⟩
  obtain ⟨b,g,rfl⟩ := d.uses v.change t
  exact .inl ⟨_,g.tag,v.right_index b⟩

namespace Packet
variable (v : Rig D S m g) (h₀ : D.Uses x t₀)
  (A : D.Packet S (g x) t₀) (w : Stroke F G K A.X A.Y (g x))

include v h₀ in
theorem prior (l : y≤x) : (D.C y).val<A.X := by
  have e := v.disc.lo h₀
  have u : D.C y≤D.C x := l.eq_or_lt.elim (fun e => (congrArg _ e).le)
    (fun q => (D.pos q h₀.1).le)
  exact (Fin.le_def.mp (u.trans e)).trans_lt A.setup.left

include v h₀ in
theorem fixed_price (l : y≤x) : D.agedPrice g w y=g y :=
  D.at_age g w y (prior v h₀ A l)

include v h₀ in
theorem stretch (l : y<x) :
    ∃ B : Packet (v.disc.push w.change) (old A.X A.Y S) (D.agedPrice g w x) (w.change.col t₀),
      B.U=A.U ∧ B.X=A.Y ∧ (w.change.col t₀).val=t₀.val ∧
      G.arrow A.U t₀.val A.X ∧ G.arrow (g y) A.X A.Y := by
  have e := origin_of_push v.disc w
  have t := A.setup.carry w.copy (A.feed v.toFleet h₀)
  rw [w.col,w.col,w.col,w.static A.setup.left,old_cut w.cu] at t
  have y₀ := (v.gear (l.trans h₀.1)).full (prior v h₀ A l.le) (A.setup.right.trans A.stop)
  have xp := (v.room.strict.shape y₀).2.2.2
  have d := v.strict l h₀.1
  have top : (w.change.col t₀).val=t₀.val := (w.right_index _).trans (old_lt A.setup.left)
  refine ⟨⟨A.Y,old A.X A.Y A.Y,A.U,?_,old_strict _ _ A.stop,?_⟩,rfl,rfl,top,
    (w.left_edge A.setup.right).mpr A.setup.first,
    w.cross_root A.setup.right (v.room.strict.lower A.setup.tech xp d.le) d⟩
  · rw [w.right_index];exact t
  intro z h b
  rw [w.right_index] at b
  exact A.above_aged e h b

end Packet
#print axioms Packet.stretch
end
end YNext.TreeBook.Table.Ledger
