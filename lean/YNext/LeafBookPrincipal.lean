import YNext.LeafBookCarried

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


def price (g : ℕ→Row) (i : ℕ) :=
  if i<u then g i else D.agedPrice g v₀ (i-(u-c))

theorem lit (g : ℕ→Row) (t : x<u) : price v₀ g x=g x := if_pos t

include pay in
theorem aged (g : ℕ→Row) (x) :
    price v₀ g (old c u x)=D.agedPrice g v₀ x := by
  rcases lt_or_ge x c with h|h
  · rw [old_lt h,lit _ _ (h.trans pay.cu),at_age D g v₀ _ (D.pos h (pay.cu.trans pay.un))]
  have := pay.cu
  rw [old_ge h,price,if_neg (by omega : ¬x+(u-c)<u),Nat.add_sub_cancel]

include pay past in
theorem origin : Origin D E₁ P Q := by
  rintro z ⟨i,a,t,rfl⟩
  rcases past t with ⟨_,w,v,u,h⟩|⟨y,w,_,v,h⟩
  · exact .inr ⟨D.real (pay.cu.trans pay.un),h.symm ▸ v.tag,h.trans_lt u⟩
  exact .inl ⟨_,v.tag,(congrArg _ h).trans (v₀.right_index _)⟩

include pay d₀ left right in
theorem price_ok (e : x<N) :
    Gear G K (L S) (E₁.C x).val (price v₀ g x) := by
  rcases lt_or_ge x u with h|h
  · rw [left h,lit _ _ h]
    exact v₀.left_gear (d₀.gear (h.trans pay.un)) (d₀.gear (pay.cu.trans pay.un))
      d₀.room (D.pos h pay.un) (d₀.lo pay.un) (D.at_level pay b)
  obtain ⟨y,_,w,rfl⟩ := tail_old pay.cu h e
  rw [right,v₀.right_index,aged pay]
  exact v₀.moved_gear (d₀.gear w) d₀.room (d₀.lo pay.un)

include pay d₀ left right in
theorem mark (t : x≤old c u m) : G.arrow 2 (E₁.C x).val (L S) := by
  have o : 2<D.row k H c b :=
    (d₀.gear (pay.cu.trans pay.un)).above.trans
      ((d₀.gear (pay.cu.trans pay.un)).earlier (D.at_level pay b))
  by_cases h : c≤x ∧ x<u
  · obtain ⟨h,v⟩ := h
    have y : c≤m := le_of_not_gt fun q => by rw [old_lt q] at t;exact q.not_ge (h.trans t)
    rw [left v]
    have f : P≤(D.C x).val := h.eq_or_lt.elim (fun w => (congrArg (fun i => Fin.val (D.C i)) w).le)
      (fun l => (Fin.lt_def.mp (D.pos l (v.trans pay.un))).le)
    exact v₀.cross_small d₀.room.two o le_rfl f (D.pos v pay.un)
      (d₀.room.pairs (D.pos v pay.un) (d₀.lo pay.un)) (.inr (d₀.mark y))
  have y : ∃ a, x=old c u a := by
    unfold old
    rcases lt_or_ge x c with l|l
    · exact ⟨x,(if_pos l).symm⟩
    have := le_of_not_gt (fun w => h ⟨l,w⟩)
    have := pay.cu
    exact ⟨x-(u-c),by split <;>omega⟩
  obtain ⟨y,rfl⟩ := y
  rw [right,v₀.right_index]
  exact v₀.right_small d₀.room.two le_rfl (d₀.mark ((old_strict _ _).le_iff_le.mp t))

end Principal
#print axioms Principal.mark
#print axioms Principal.price_ok
end
end YNext.TreeBook.Table.Ledger
