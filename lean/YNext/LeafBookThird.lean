import YNext.LeafBookDouble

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

theorem Foreign.issue (v : Rig D S m g) (a : D.Foreign k c H j)
    (pay : Payment r n M c u k H) (w : D.Cache S g k c H j) :
    ∃ G S' g', ∃ E : Ledger G r n M, Travel K F G ∧ E.Rig S' m g' ∧ E.Prepared k c u H := by
  let A := w.packet
  let t := D.T k j (Word.head j H) c
  have h : D.Uses (H j) t := D.used_head pay j
  obtain ⟨G,⟨z⟩⟩ := activate v.room.strict A.setup.first
  obtain ⟨E,e,q,r,p⟩ := a.grant pay v.disc z A.setup.band
  have x := v.gear h.1
  have y : 2<A.U := x.above.trans (x.earlier A.setup.band)
  have low : A.X<S := A.setup.right.trans A.stop
  have f : Origin D E t.val A.X := by
    rintro j ⟨i,b,u,rfl⟩
    rcases p u with ⟨_,g⟩|⟨t,h,rfl⟩
    · exact .inr ⟨h.tag,g.symm ▸ h.tag,g.trans_lt z.cu⟩
    exact .inl ⟨_,h.tag,z.right_index _⟩
  refine ⟨G,_,_,E,.step z,⟨v.toFleet.moved z low y e r,?_⟩,q⟩
  intro i b u
  rcases p u with ⟨iy,l⟩|⟨t,h,rfl⟩
  · rw [iy,at_age _ _ _ _ (a.label_lt pay v.disc.toClean),show b=z.left t from Fin.ext l]
    refine ⟨w.first,w.second,A.U,w.extra.initial z w.low,
      (w.low.trans low).trans_le (by unfold old;split <;> omega),?_⟩
    rintro j ⟨i,b,u,rfl⟩ b₀
    rcases p u with ⟨_,a⟩|⟨q,_,rfl⟩
    · exact (b₀.ne a.symm).elim
    rw [z.right_index] at b₀ ⊢
    have t₀ : t.val≤q.val := by
      by_contra! m
      rw [old_lt m] at b₀;exact (m.not_ge b₀.le)
    exact w.low.trans_le (Stroke.ages t₀)
  obtain ⟨p₀⟩ := v.pack h
  exact p₀.ship z f v.toFleet h

theorem Rig.prepare (v : Rig D S m g) (p : Payment r n M c u k H) :
    ∃ G S' g', ∃ E : Ledger G r n M, Travel K F G ∧ E.Rig S' m g' ∧ E.Prepared k c u H := by
  rcases v.disc.split v.room.strict.full p with ⟨E,d,e,h⟩|⟨j,a⟩
  · exact ⟨F,S,g,E,.refl _,v.refresh d e,h⟩
  obtain ⟨G,S',g',E,e,h,t,⟨w⟩⟩ := Foreign.reserve v a p
  obtain ⟨L,V,k,U,y,z,x⟩ := Foreign.issue h t p w
  exact ⟨L,V,k,U,e.thenDo y,z,x⟩

theorem Rig.step (v : Rig D S m g) (p : Payment r n M c u k H) :
    ∃ G S' g', ∃ E : Ledger G r (n+(u-c)) (fire M c u k H),
      Travel K F G ∧ Rig E S' (old c u m) g' := by
  obtain ⟨G,S',g',E,e,h,q⟩ := v.prepare p
  obtain ⟨B,Y,y,U,w,z⟩ := h.settle p q
  exact ⟨B,Y,y,U,e.thenDo w,z⟩

#print axioms Foreign.issue
#print axioms Rig.prepare
#print axioms Rig.step
end
end YNext.TreeBook.Table.Ledger
