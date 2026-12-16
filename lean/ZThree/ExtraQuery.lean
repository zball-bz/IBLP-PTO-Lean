import ZThree.WitnessPanel

/-! A bounded query over the already computed earlier readings.
Its value is independent of the surrounding complete table.
A request combines an arbitrary such query with the gamma value of
one marker. -/
namespace GapStudy.ThreeSort.Local.Obj.Clock
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S : Space D} {P G g h z b i x y p : Obj D} {φ ψ : Query}

def Ask (W : Scope D) (K : Space D) (P G : Obj D) (φ ψ : Query) (b i x y p : Obj D) :=
  ∃ g, W.has g ∧ Table W K P G φ b g ∧ ∃ v, W.has v ∧ PredSet b v ∧
    ψ.Force P v (Signals W K G g b i) (values i x y) p

def Accept (W : Scope D) (K : Space D) (P G : Obj D) (φ ψ : Query) (b i x y p : Obj D) :=
  Gamma W K P G φ b i y p ∧ Ask W K P G φ ψ b i x y p

theorem signals_coherent (H : Gauge W K P G) (d : W.has b) (o : Ordinal b)
    (u : W.has g) (w : W.has h) (a : Table W K P G φ z g)
    (c : Table W K P G φ b h) (s : Ordinal z)
    (q : mem b z ∨ b=z) (k : Here i) :
    Signals W K G g b i = Signals W K G h b i :=
  signals_eq W K G o (mem_clock.mpr ⟨.inr rfl,k⟩) fun _ l _ =>
    compare H d o u w a c (clock_inclusion s q) (.refl _) _ l

theorem ask_iff (H : Gauge W K P G) (d : W.has b) (o : Ordinal b)
    (u : W.has g) (a : Table W K P G φ z g) (s : Ordinal z)
    (q : mem b z ∨ b=z) (k : Here i) {v : Obj D} (t : W.has v) (l : PredSet b v) :
    Ask W K P G φ ψ b i x y p ↔
      ψ.Force P v (Signals W K G g b i) (values i x y) p := by
  constructor
  · rintro ⟨h,w,c,v',_,e,r⟩
    rw [signals_coherent H d o u w a c s q k,←e.unique l]
    exact r
  intro f
  obtain ⟨h,w,c⟩ := table H φ d o
  rw [signals_coherent H d o u w a c s q k] at f
  exact ⟨h,w,c,v,t,l,f⟩

theorem accept_level (H : Gauge W K P G) (d : W.has (ordinal S))
    (u : W.has g) (a : Table W K P G φ z g) (s : Ordinal z)
    (q : mem (ordinal S) z ∨ ordinal S=z) (k : Here i) :
    Accept W K P G φ ψ (ordinal S) i x y p ↔
      Read g (pair (ordinal S) i) y p ∧
      ψ.Force P (level S) (Signals W K G g (ordinal S) i) (values i x y) p :=
  and_congr (gamma_read H d (ordinal_ord _) u a s q k)
    (ask_iff H d (ordinal_ord _) u a s q k (Scope.lower_level d) (level_order _))

#print axioms accept_level
end GapStudy.ThreeSort.Local.Obj.Clock
