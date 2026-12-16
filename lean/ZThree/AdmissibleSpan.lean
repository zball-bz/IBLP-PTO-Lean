import ZThree.ReflectRequest

/-!
Supply at a smaller endpoint for any fixed finite list of request
formulas. The condition is uniform for all slots, all parameters
of the smaller endpoint and every further extension. The parameter
map is the inverse collapse, not a separate choice per request.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A S T : Space D} {P G g a p q b i x y : Obj D} {φ ψ : Query}
    {j : Obj D → Obj D}

def ReflectAt (W : Scope D) (K : Space D) (P G : Obj D) (φ ψ : Query) (S T : Space D)
    (j : Obj D → Obj D) (i p : Obj D) :=
  ∀ q, Stronger P p q → ∀ x, Inside S x →
    (∃ y, Accept W K P G φ ψ (ordinal T) i (j x) y q) →
      ∃ y, Accept W K P G φ ψ (ordinal S) i x y q

theorem Clock.accept_regular (H : Gauge W K P G) (u : W.has (ordinal S)) (d : Here i)
    (x y : Obj D) (φ ψ : Query) :
    Regular P (Accept W K P G φ ψ (ordinal S) i x y) := by
  obtain ⟨g,k,t⟩ := Clock.table H φ u (ordinal_ord S)
  have z := t.signal_regular H u (ordinal_ord _) k (mem_clock.mpr ⟨.inr rfl,d⟩)
  refine (gamma_regular H φ u i y).conj ?_
  refine (ψ.regular z (level S) (values i x y)).congr ?_
  exact fun _ _ => (ask_iff H u (ordinal_ord _) k t (ordinal_ord _) (.inr rfl) d
    (Scope.lower_level u) (level_order _)).symm

namespace Span
variable (U : Span W K A P G φ)

def Checked (U : Span W K A P G φ) (ps : List Query) :=
  U.Ready ∧ GraphCare (level A) U.t ∧ ∀ ψ ∈ ps, FindAll W K A P G U.big ψ U.t U.q

theorem suitable (H : Gauge W K P G) (u : W.has (ordinal A))
    (h : High W K (ordinal A)) (φ : Query)
    (w : W.has a) (m : Sub a (level A)) (b : Countable W a) (k : mem p P)
    (ps : List Query) :
    ∃ U : Span W K A P G φ, Sub a U.t ∧ Stronger P p U.r ∧ U.Checked ps := by
  obtain ⟨g,z,R⟩ := H.panel u h φ
  have v := Achievable.all_list R.setup (FindAll W K A P G g) ps (fun ψ _ => R.search ψ)
  have d := ((graph_demand R.setup).and R.setup (pair_care_demand R.setup)).toGoal P
  have e := ((R.decisions φ).and R.setup d).and R.setup v
  obtain ⟨B,L,t,f,q,r,C,s,v',⟨l,c,f'⟩,w⟩ := H.force.synchronize u h e w m b k
  obtain ⟨j,d⟩ := C.toCondensed.inverse
  obtain ⟨T,p',t'⟩ := table H φ C.upper (ordinal_ord B)
  exact ⟨⟨B,L,t,f,j,q,r,g,T,z,R,C,d,f',p',t'⟩,s,⟨C.extension.1,v'.trans C.extension.2⟩,l,c,w⟩

theorem reflect_at {ps : List Query} (c : U.Checked ps) (m : ψ ∈ ps)
    (k : S ≤ U.B) (d : U.up (ordinal S)=ordinal T) (n : Here i) :
    ReflectAt W K P G φ ψ S T U.j i U.r := by
  have l : U.Below (ordinal S) := by
    by_cases h : U.B ≤ S
    · exact .inr (ordinal_eq.mpr ⟨k,h⟩)
    exact .inl (ordinal_lt.mpr (Space.lt_iff.mpr h))
  intro q u x a t
  rw [←d] at t
  obtain ⟨y,h⟩ := U.reflect c.1 (c.2.2 ψ m) l n (a.up k) u t
  exact ⟨_,(Clock.accept_regular U.gauge (U.sub_upper l) n x y φ ψ).keep _ U.top_valid h q u⟩

theorem reflect_critical {ps : List Query} (c : U.Checked ps) (m : ψ ∈ ps) (n : Here i) :
    ReflectAt W K P G φ ψ U.L K id i U.r := by
  have e := U.matchUp.toAlignedHull.critical U.inv
  have t := U.reflect_at c m U.matchUp.ltB.1
    ((U.at_old (ordinal_lt.mpr U.matchUp.ltB)).trans e) n
  intro q d x h u
  have v := U.matchUp.toAlignedHull.includes U.inv U.force.data.first.1 h
  exact t _ d x h (by rw [v];exact u)

theorem move_top {ps : List Query} (c : U.Checked ps) (n : Here i) (m : mem y U.t)
    (t : Stronger P p U.r) (b : mem p P)
    (d : Gamma W K P G φ (ordinal A) i y p) :
    Gamma W K P G φ (ordinal U.B) i (U.f y) U.r := by
  have g := (gamma_regular U.gauge φ U.panel.upper i y).keep _ b d _ t
  have l := U.matchUp.iso.image _ ⟨m,U.matchUp.inside m⟩
  exact (U.top_gamma c.1 n l (.refl U.top_valid)).mpr (by
    rw [U.inv.undo U.matchUp.toCondensed m];exact g)

end Span
#print axioms Span.suitable
#print axioms Span.reflect_at
#print axioms Span.move_top
end GapStudy.ThreeSort.Local.Obj
