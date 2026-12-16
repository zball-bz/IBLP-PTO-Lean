import YNext.LeafBookPrincipal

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
namespace Principal
variable (pay : Payment r n M c u k H) (lastKey : b.val+1=K)
    (v₀ : Stroke F G K (D.C c).val (D.C u).val (D.row k H c b))
    (d₀ : Rig D S m g) (rights : D.Prepared k c u H)
local notation "P" => Fin.val (D.C c)
local notation "Q" => Fin.val (D.C u)
local notation "N" => n+(u-c)
local notation "M₁" => fire M c u k H
local notation "L" => old P Q
variable {E₁ : Ledger G r (n+(u-c)) (fire M c u k H)}
    (left : ∀ ⦃x⦄, x<u → (E₁.C x).val=(D.C x).val)
    (right : ∀ x, E₁.C (old c u x)=v₀.change.col (D.C x))
    (past : ∀ ⦃x a⦄, E₁.Uses x a →
        (x<u ∧ ∃ t, D.Uses x t ∧ t<D.C u ∧ a.val=t.val) ∨
        ∃ y t, x=old c u y ∧ D.Uses y t ∧ a=v₀.change.col t)


include pay past d₀ in
theorem packets (q : E₁.Uses x w₀) :
    Nonempty (E₁.Packet (L S) (price v₀ g x) w₀) := by
  have f := origin (E₁:=E₁) pay v₀ past
  rcases past q with ⟨xu,t,h,l,u₀⟩|⟨y,t,rfl,h,rfl⟩
  · obtain ⟨p⟩ := d₀.pack h
    rw [lit v₀ g xu,show w₀=v₀.left t from Fin.ext u₀]
    exact p.stay v₀ f (D.real pay.un) l
  rw [aged pay v₀]
  obtain ⟨p⟩ := d₀.pack h
  exact p.ship v₀ f d₀.toFleet h

include pay d₀ left right past in
theorem rigged (d : E₁.Disciplined) : Rig E₁ (L S) (old c u m) (price v₀ g) := by
  have o : 2<D.row k H c b :=
    (d₀.gear (pay.cu.trans pay.un)).above.trans
      ((d₀.gear (pay.cu.trans pay.un)).earlier (D.at_level pay b))
  have y := d₀.marked
  refine ⟨⟨d₀.pos,?_,v₀.fits d₀.room (d₀.lo pay.un) o,d,
    fun _ => price_ok pay v₀ d₀ left right,fun _ => mark pay v₀ d₀ left right⟩,
      fun _ _ => packets pay v₀ d₀ past⟩
  unfold old;split <;> omega

end Principal

theorem Rig.settle (d₀ : Rig D S m g)
    (p : Payment r n M c u k H) (q : D.Prepared k c u H) :
    ∃ G S' g', ∃ E : Ledger G r (n+(u-c)) (fire M c u k H),
      Travel K F G ∧ Rig E S' (old c u m) g' := by
  let b : Fin K := ⟨K-1,by have := d₀.pos;omega⟩
  have t : b.val+1=K := by unfold b;dsimp;have := d₀.pos;omega
  obtain ⟨G,⟨v⟩⟩ := activate d₀.room.strict (D.at_cut p t)
  obtain ⟨E,d,l,w,e⟩ := Paid.payment p t v d₀.disc q
  exact ⟨G,_,_,E,.step v,Principal.rigged p v d₀ l w e d⟩

#print axioms Principal.rigged
#print axioms Rig.settle
end
end YNext.TreeBook.Table.Ledger
