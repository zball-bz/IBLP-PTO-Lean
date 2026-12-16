import YNext.LeafBookThird
import YNext.TreeRelease
import OneYTruth.OmegaPTO.TableTravel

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

theorem Rig.restart (h₀ : Rig D S m g) (l : x<m) :
    ∃ G, ∃ E : Ledger G r n M, Released F G K ∧ Rig E S x g := by
  obtain ⟨G,⟨w⟩⟩ := activate h₀.room.strict (h₀.mark le_rfl)
  let B := shorten G F.width
  have z : D.FitsIn S := fun _ l => h₀.lo l
  let d := h₀.disc
  let E : Ledger B r n M := d.toClean.push w.restore z d.nest
  have p : E.Disciplined := ⟨d.toClean.push_clean w.restore z d.nest,
    d.toClean.push_nested w.restore z d.nest,d.labels⟩
  refine ⟨B,E,w.released h₀.room,⟨h₀.pos,l.trans h₀.marked,w.remaining h₀.room,p,
    fun i t => w.still h₀.room (h₀.gear t),?_⟩,?_⟩
  · intro y q
    exact w.new_mark h₀.room (D.pos (q.trans_lt l) h₀.marked)
  intro y t m
  obtain ⟨a⟩ := h₀.pack (show D.Uses y t from m)
  exact ⟨a.X,a.Y,a.U,w.retained h₀.room a.setup a.stop,a.stop,a.before⟩

def Bears (K r n : ℕ) (M : Table K) (m : ℕ) (F : Frame) :=
  ∃ S g, ∃ D : Ledger F r n M, D.Rig S m g

theorem Bears.travel (v : Bears K r n M x F) {N : Table K} {e : ℕ→ℕ}
    (p : OmegaY.PTO.Table.Travel r n M m N e) :
    ∃ G, Travel K F G ∧ Bears K r m N (e x) G := by
  induction p generalizing F x with
  | refl => exact ⟨F,.refl _,v⟩
  | step p =>
    obtain ⟨S,g,D,q⟩ := v
    obtain ⟨G,S',g',E,l,w⟩ := q.step p
    exact ⟨G,l,S',g',E,w⟩
  | trans _ _ a b =>
    obtain ⟨G,h,q⟩ := a v
    obtain ⟨H,t,s⟩ := b q
    exact ⟨H,h.thenDo t,s⟩

theorem Bears.lower (v : Bears K r n M x F) {N : Table K} {e : ℕ→ℕ}
    (p : OmegaY.PTO.Table.Travel r n M m N e) (h : y<e x) :
    ∃ G H, Travel K F G ∧ Released G H K ∧ Bears K r m N y H := by
  obtain ⟨G,l,S,g,D,z⟩ := v.travel p
  obtain ⟨H,E,t,r⟩ := z.restart h
  exact ⟨G,H,l,t,S,g,E,r⟩

#print axioms Rig.restart
#print axioms Bears.lower
end
end YNext.TreeBook.Table.Ledger
