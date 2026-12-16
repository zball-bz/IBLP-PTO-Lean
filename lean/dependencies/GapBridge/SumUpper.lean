import GapBridge.TowerBounds

/-! Rank of a sum with a new greatest element. The bound is a
principal ordinal, so each finite sum below it stays strictly below. -/
namespace OmegaY.PTO.Gap.BlockSum
open OneY.PairPTO Ordinal
open scoped Ordinal
noncomputable section
variable (F : ℕ → ℕ → ℕ → Prop) [h : ∀ i, IsWellOrder ℕ (F i)]

def total : ℕ → Ordinal.{0}
  | 0 => 0
  | r+1 => total r + type (F r)

theorem monotone : Monotone (total F) :=
  monotone_nat_of_le_succ fun i => by rw [total];exact le_self_add

def mark (x : ℕ) :=
  total F (x-1).unpair.1 + typein (F (x-1).unpair.1) (x-1).unpair.2

@[simp] theorem mark_pt (r i : ℕ) :
    mark F (GOneSum.pt r i)=total F r+typein (F r) i := by
  exact congrArg (fun p : ℕ × ℕ => total F p.1 + typein (F p.1) p.2) (Nat.unpair_pair r i)

theorem mark_bound (r i : ℕ) : mark F (GOneSum.pt r i) < total F (r+1) := by
  rw [mark_pt,total];exact add_lt_add_right (typein_lt_type _ _) _

theorem mark_inc {x y : ℕ} (v : cmp F x y) (hy : y≠0) : mark F x < mark F y := by
  rcases GOneSum.partition x with rfl|⟨r,x,rfl⟩
  · exact (lt_irrefl _ v.1).elim
  obtain ⟨s,y,rfl⟩ := (GOneSum.partition y).resolve_left hy
  rcases (block F _ _ _ _).mp v with lt|⟨rfl,l⟩
  · have p := (mark_bound F r x).trans_le (monotone F lt)
    rw [mark_pt]
    rw [mark_pt] at p
    rw [mark_pt]
    exact p.trans_le le_self_add
  rw [mark_pt,mark_pt];exact add_lt_add_right ((typein_lt_typein _).mpr l) _

theorem at_point (x : ℕ) (hx : x≠0) : typein (cmp F) x ≤ mark F x := by
  induction x using (ordered F).wf.induction with
  | h x ih =>
    apply le_of_forall_lt
    intro t l
    obtain ⟨y,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
    have a := (typein_lt_typein _).mp l
    exact (ih y a a.1.ne').trans_lt (mark_inc F a hx)

theorem from_blocks {z : Ordinal.{0}} (nz : 0<z) (e : ω^z=z)
    (u : ∀ i, type (F i)<z) : type (cmp F) ≤ Order.succ z := by
  have p := isPrincipal_add_omega0_opow z
  rw [e] at p
  have a (n : ℕ) : total F n<z := by
    induction n with
    | zero => exact nz
    | succ n ih => rw [total];exact p ih (u n)
  have l {x : ℕ} (hx : x≠0) : typein (cmp F) x<z := by
    obtain ⟨i,y,rfl⟩ := (GOneSum.partition x).resolve_left hx
    exact (at_point F _ hx).trans_lt ((mark_bound F i y).trans (a _))
  have b : typein (cmp F) 0 ≤ z := by
    apply le_of_forall_lt
    intro t g
    obtain ⟨x,rfl⟩ := typein_surj _ (g.trans (typein_lt_type _ _))
    exact l (by rintro rfl; exact (lt_irrefl _ g))
  apply le_of_forall_lt
  intro t g
  obtain ⟨x,rfl⟩ := typein_surj _ g
  by_cases v : x=0
  · subst x; exact Order.lt_succ_of_le b
  exact (l v).trans_le (Order.le_succ _)

end
#print axioms from_blocks
end OmegaY.PTO.Gap.BlockSum
