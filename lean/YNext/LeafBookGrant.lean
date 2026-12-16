import YNext.LeafBookIssue

namespace YNext.TreeBook.Table.Ledger
open OmegaY
open OmegaY.PTO (Table Word Price old old_lt old_ge old_strict old_cut Stem stem_bump bump_degree bump_coeff_same)
open OmegaY.PTO.Table hiding Ledger Start InBand ticket_complete
open Row (bump)
open scoped Classical
noncomputable section
variable {F G : Frame} {K r n k i x y z a c u v L : ℕ} {M : Table K} {j l b : Fin K}
  {s t H : Word K} {D : Ledger F r n M} {E : Ledger G r n M}

namespace Foreign
variable (q : D.Foreign k c H j) (pay : Payment r n M c u k H)
    (d₀ : D.Disciplined) {U : Row} {p : ℕ}
    (step : Stroke F G K (D.T k j (Word.head j H) c).val p U)
    (band : InBand K r U)
local notation "T₀" => D.T k j (Word.head j H) c
local notation "W" => step.change
local notation "E₀" => d₀.push W


include q pay d₀ band in
theorem grant :
    ∃ E : Ledger G r n M,
      E.Disciplined ∧ E.Prepared k c u H ∧
      (∀ x, E.C x=step.change.col (D.C x)) ∧
      (∀ ⦃x a⦄, E.Uses x a →
        (x=H j-1 ∧ a.val=(T₀).val) ∨
        ∃ t, D.Uses x t ∧ a=step.change.col t) := by
  obtain ⟨E,g,s,b,v⟩ := (invoice q pay d₀ step band).finish
    (d₀.moved W) (anchored q pay d₀ step band)
  refine ⟨E,g,b,fun x => congrFun s.C x,?_⟩
  intro x z u
  rcases v u with a|⟨p,rfl⟩
  · exact .inr (d₀.uses W a)
  exact .inl ⟨p,rfl⟩

end Foreign
#print axioms Foreign.grant
end
end YNext.TreeBook.Table.Ledger
