import YNext.LeafBookRig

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
variable {N : Table K} {D' : Ledger G r k N}


/-! Each new tag is either an aged tag or a copy of a tag from
the old left interval. A left-only issuance is allowed only when the
cut itself was an old head. Thus a technical cut made inside a
private pair cannot split another pair. -/
def Origin (D : Ledger F r n M) (E : Ledger G r k N) (p q : ℕ) :=
  ∀ ⦃z⦄, E.Tagged z → (∃ t, D.Tagged t ∧ z=old p q t) ∨ D.Tagged p ∧ D.Tagged z ∧ z<q

theorem Origin.fresh (e : Origin D D' p q) (w : D'.Tagged z) (l : p<z) : q≤z ∨ D.Tagged z := by
  rcases e w with ⟨t,_,rfl⟩|⟨_,t,_⟩
  · left
    rcases lt_or_ge t p with c|c
    · rw [old_lt c] at l;omega
    rw [old_ge c];omega
  exact .inr t

namespace Packet
variable (v₀ : Packet D S (g x) t₀)
include v₀

theorem above_aged (e : Origin D D' p q) (w : D'.Tagged z) (l : old p q t₀.val<z) :
    old p q v₀.Y<z := by
  rcases e w with ⟨t,h,rfl⟩|⟨a,t,y⟩
  · exact old_strict p q (v₀.before h ((old_strict _ _).lt_iff_lt.mp l))
  have v : t₀.val<p := by
    unfold old at l
    split at l <;> omega
  rw [old_lt (v₀.before a v)]
  rw [old_lt v] at l
  exact v₀.before t l

theorem above_left (e : Origin D D' p q) (w : D'.Tagged z)
    (l : t₀.val<z) (r : v₀.Y<q) : v₀.Y<z := by
  rcases e w with ⟨t,h,rfl⟩|⟨_,t,_⟩
  · rcases lt_or_ge t p with b|b
    · rw [old_lt b] at l ⊢
      exact v₀.before h l
    rw [old_ge b];omega
  exact v₀.before t l

theorem ship (v : Stroke F G K p q U) (e : Origin D D' p q)
    (d : Fleet D S m g) (h : D.Uses x t₀) :
    Nonempty (Packet D' (old p q S) (v.copy.row (D.C x).val (g x)) (v.change.col t₀)) := by
  have b := v₀.setup.carry v.copy (v₀.feed d h)
  rw [v.col,v.col,v.col] at b
  refine ⟨old p q v₀.X,old p q v₀.Y,v.copy.row t₀.val v₀.U,?_,old_strict _ _ v₀.stop,?_⟩
  · rw [v.right_index];exact b
  intro z h₀ a
  rw [v.right_index] at a
  exact v₀.above_aged e h₀ a

theorem stay (v : Stroke F G K p q U) (e : Origin D D' p q)
    (g₀ : D.Tagged q) (l : t₀.val<q) :
    Nonempty (Packet D' (old p q S) (g x) (v.left t₀)) := by
  have u := v₀.before g₀ l
  refine ⟨v₀.X,v₀.Y,v₀.U,v₀.setup.initial v u,?_,?_⟩
  · exact v₀.stop.trans_le (by unfold old;split <;> omega)
  exact fun z r t => v₀.above_left e r t u

end Packet

#print axioms Packet.ship
#print axioms Packet.stay
end
end YNext.TreeBook.Table.Ledger
