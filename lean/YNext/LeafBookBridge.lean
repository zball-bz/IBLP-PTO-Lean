import YNext.LeafBookColumn

namespace YNext.TreeBook.Table.Ledger
open OmegaY
open OmegaY.PTO (Table Word Price old old_lt old_ge old_strict old_cut Stem stem_bump bump_degree bump_coeff_same)
open OmegaY.PTO.Table hiding Ledger Start InBand ticket_complete
open Row (bump)
open scoped Classical
noncomputable section
variable {F G : Frame} {K r n k i x y z a c u v L : ℕ} {M : Table K} {j l b : Fin K}
  {s t H : Word K} {D : Ledger F r n M} {E : Ledger G r n M}

namespace Paid
variable (pay : Payment r n M c u k H) (lastKey : b.val+1=K)
    (v₀ : Stroke F G K (D.C c).val (D.C u).val (D.row k H c b))
    (d₀ : D.Disciplined) (rights : D.Prepared k c u H)
local notation "W" => v₀.change
local notation "E₀" => d₀.push W


/-! A payment over the ordered leaf splice. Unlike a mountain
expansion, the seam is at the physical target itself. -/

theorem cutoff : (port lastKey v₀).j=(E₀).C c := (port_root lastKey v₀).trans (root v₀).symm

include pay lastKey rights in
def bridge : Bridge D E₀ k c u H where
  pay := pay
  clean := d₀
  prepared := rights
  target := d₀.moved W
  nf := v₀.align.orig.full
  ng := v₀.target.full
  C := point v₀
  pos := fun _ _ => pos pay v₀
  L := v₀.left
  left := fun _ => left v₀
  right := fun _ _ => aged pay v₀ _
  place := fun _ _ => rfl
  fence := by
    intro a l
    change v₀.left a<v₀.change.col (D.C c)
    rw [root];exact l
  literal := fun _ _ _ _ l p => v₀.left_cover p l
  seen := by
    intro i x ir xu
    obtain ⟨a,g,h⟩ := d₀.band ir (xu.trans pay.un)
    rw [left v₀ xu]
    refine ⟨a,?_,h⟩
    change a∈G.leaves (D.C x).val
    rw [v₀.left_leaf _ (D.pos xu pay.un)]
    exact g
  active := rfl
  fixed := by
    intro i j s x ir a l
    exact ⟨v₀.old_left l,(W).report_fixed (x:=D.T i j s x) (v₀.stationary l) _ _⟩
  reflect := by
    intro i j s x ir a l
    exact loc v₀ l
  mixed := by
    intro i j s x y ir a xu new e
    obtain ⟨z,q,h⟩ := short_mixed pay lastKey (port lastKey v₀) d₀.toClean ir
      (constant v₀ d₀) (d₀.moved W).own (cutoff lastKey v₀ d₀) a xu new e
    exact (show z=v₀.left (D.T i j s x) from Fin.ext q) ▸ h
  exact_left := by
    intro i x y s ir xy yu m l hl
    rw [left v₀ (xy.trans yu),left v₀ yu]
    exact v₀.left_path (D.exact_path ir xy (yu.trans pay.un) m _ hl) (D.pos yu pay.un)
  exact_cross := by
    intro i x y s ir cx xu cy yn m l hl
    have eq : l=b := by omega
    subst l
    obtain ⟨z,q,h⟩ := seam pay lastKey (port lastKey v₀) (constant v₀ d₀) (d₀.moved W).own
      (cutoff lastKey v₀ d₀) ir cx xu cy yn m (rights ir cx xu cy yn m)
    rw [left v₀ xu]
    exact (show z=v₀.left (D.C x) from Fin.ext q) ▸ h

include pay lastKey rights d₀ in
theorem payment :
    ∃ E : Ledger G r (n+(u-c)) (fire M c u k H),
      E.Disciplined ∧
      (∀ ⦃x⦄, x<u → (E.C x).val=(D.C x).val) ∧
      (∀ x, E.C (old c u x)=v₀.change.col (D.C x)) ∧
      (∀ ⦃x a⦄, E.Uses x a →
        (x<u ∧ ∃ t, D.Uses x t ∧ t<D.C u ∧ a.val=t.val) ∨
        ∃ y t, x=old c u y ∧ D.Uses y t ∧ a=v₀.change.col t) := by
  let p := bridge pay lastKey v₀ d₀ rights
  refine ⟨p.combine,p.combined,?_,aged pay v₀,?_⟩
  · intro x xu
    exact congrArg Fin.val (left v₀ xu)
  intro x a e
  rcases p.uses e with ⟨t,g,q,rfl⟩|⟨y,rfl,g⟩
  · have xu : x<u := by
      have lt := (d₀.lo g).trans_lt q
      rcases lt_trichotomy x u with l|rfl|l
      · exact l
      · exact (lt.ne rfl).elim
      exact (lt.not_gt (D.pos l g.1)).elim
    exact .inl ⟨xu,t,g,q,p.place q⟩
  obtain ⟨t,b,h⟩ := d₀.uses W g
  exact .inr ⟨y,t,rfl,b,h⟩
end Paid
#print axioms Paid.bridge
#print axioms Paid.payment
end
end YNext.TreeBook.Table.Ledger
