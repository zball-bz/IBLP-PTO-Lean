import ZThree.PreparingRows

/-! One new physical row is good if each block can be challenged
on the original winning board. The induction index here is the
actual internal number of preceding blocks. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}

variable [_root_.Countable M.R] [_root_.Countable M.F]
    {R : (digits D t).N}

theorem blocks_available (p : Plays t H v θ) (h : W.has c) (a : Cert v G θ c r d)
    (f : ∀ n w, Prior t d R n w → Cert v G θ c r w →
      ∃ u, Challenge t v G θ d (nextBlock t d R n) u) :
    ∀ n, ∃ w, Prior t d R n w ∧ Cert v G θ c r w := by
  let L := fun (v : Generic W K P) θ (y : ((Obj D × Obj D) × Obj D) × Obj D) (n : (A).N) =>
    AtBlock t v G θ y.1.1.1 y.1.1.2 y.1.2 (digit y.2) n
  have u := (((Active.one h).extra (Scope.down H.numbers.omega a.index)).extra
    (a.owned H h)).extra (Scope.down H.numbers.omega (nat_mem D R))
  have q := number_rule t (H:=H) (v:=v) (φ:=θ) (Q:=L) u (by unfold L;lab_form)
  dsimp only [L] at q
  erw [digit_num D R] at q
  have k : ∀ n, AtBlock t v G θ c r d R n := by
    refine q ?_
    intro n ih
    rcases zero_or_next n with rfl|⟨j,rfl⟩
    · exact (reached_iff _).mpr ⟨d,.inl ⟨rfl,rfl⟩,a⟩
    obtain ⟨w,y,m⟩ := (reached_iff _).mp (ih _ (succ_gt j))
    obtain ⟨u,q⟩ := f _ _ y m
    obtain ⟨z,e,b⟩ := a.carries q p h
    exact (reached_iff _).mpr ⟨z,.inr ⟨j,(add_one A j).symm,e.toCarried⟩,b⟩
  exact fun n => (reached_iff _).mp (k n)

theorem single_row {j : ℕ} (E : Arena W K j) {H : Gauge W K P E.G}
    {R : M.N} (p : Plays t H v θ) (h : W.has c) (a : Cert v E.G θ c r d)
    (f : Arith.Moves.Positive A (pivot A R) → ∀ n w, Prior t d R n w →
      Cert v E.G θ c r w → ∃ u, Challenge t v E.G θ d (nextBlock t d R n) u) :
    E.good (Arith.Moves.append A (raw A (sheet d)) R) := by
  refine E.single (s:=sheet d) (x:=R) (a.paint p h).base.live (a.good p h) ?_
  intro e n
  obtain ⟨w,b,q⟩ := blocks_available p h a (f e) n
  exact ⟨sheet w,b.numeric,q.good p h⟩

#print axioms blocks_available
#print axioms single_row
end GapStudy.ThreeSort.Local.Obj.Lab
