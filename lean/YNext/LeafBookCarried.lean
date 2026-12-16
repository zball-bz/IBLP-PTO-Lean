import YNext.LeafBookOrigin

namespace YNext.TreeBook.Table.Ledger
open OmegaY
open OmegaY.PTO (Table Word Price old old_lt old_ge old_strict old_cut Stem stem_bump bump_degree bump_coeff_same)
open OmegaY.PTO.Table hiding Ledger Start InBand ticket_complete
open Row (bump)
open scoped Classical
noncomputable section
variable {F G : Frame} {K r n k i x y z a c u v L : ℕ} {M : Table K} {j l b : Fin K}
  {s t H : Word K} {D : Ledger F r n M} {E : Ledger G r n M}
variable {S T V m p q : ℕ} {g h : ℕ→Row} {U : Row} {t₀ : Fin F.width} {w₀ : Fin G.width}

/-! Old heads after any auxiliary cut. The mark is the same
logical name. Its physical representative has moved through the cut. -/

def agedPrice (D : Ledger F r n M) (g : ℕ→Row) (v : Stroke F G K p q U) (x : ℕ) :=
  v.copy.row (D.C x).val (g x)

theorem Fleet.moved (h : Fleet D S m g) (v : Stroke F G K p q U) (q₀ : q<S) (l : 2<U)
    (d : E.Disciplined) (e : ∀ x, E.C x=v.change.col (D.C x)) :
    Fleet E (old p q S) m (D.agedPrice g v) := by
  refine ⟨h.pos,h.marked,v.fits h.room q₀ l,d,?_,?_⟩
  · intro x y
    rw [e,v.right_index]
    exact v.moved_gear (h.gear y) h.room q₀
  intro x y
  rw [e,v.right_index]
  exact v.right_small h.room.two le_rfl (h.mark y)

theorem at_age (D : Ledger F r n M) (g : ℕ→Row) (v : Stroke F G K p q U) (i : ℕ)
    (h : (D.C i).val<p) : D.agedPrice g v i=g i :=
  v.static h _

theorem Rig.carry (p₀ : Rig D S m g) (v : Stroke F G K p q U)
    (q₀ : q<S) (l : 2<U) :
    Rig (p₀.disc.push v.change) (old p q S) m (D.agedPrice g v) := by
  let E := p₀.disc.push v.change
  have e : Origin D E p q := by
    rintro z ⟨i,a,t,rfl⟩
    obtain ⟨b,g,rfl⟩ := p₀.disc.uses v.change t
    exact .inl ⟨_,g.tag,v.right_index b⟩
  refine ⟨p₀.toFleet.moved v q₀ l (p₀.disc.moved v.change) (fun _ => rfl),?_⟩
  intro x a t
  obtain ⟨b,h,rfl⟩ := p₀.disc.uses v.change t
  obtain ⟨u⟩ := p₀.pack h
  exact u.ship v e p₀.toFleet h

/-- A finite chain of ordinary or preparatory vertical cuts. -/
inductive Travel (K : ℕ) : Frame→Frame→Prop where
  | refl (F : Frame) : Travel K F F
  | step {F G : Frame} {c u : ℕ} {b : Row} : Stroke F G K c u b → Travel K F G
  | thenDo {F G H : Frame} : Travel K F G → Travel K G H → Travel K F H

#print axioms Fleet.moved
#print axioms Rig.carry
end
end YNext.TreeBook.Table.Ledger
