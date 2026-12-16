import ZThree.RankTest

/-! Uniform Delta-one truth of a fixed concrete row equation.
Both signs have an existential certificate, and validity is
independent of which complete table supplies the row.
-/
namespace GapStudy.ThreeSort.Local.Obj.Clock
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G b g i x p : Obj D} {φ : Query}
    {X : Type} {τ : Input D X} {u v d e t : X → Obj D}

def Access (g b i x p : Obj D) :=
  ∃ k, before k g ∧ k=pair b i ∧ Read g k x p

theorem access : Access g b i x p ↔ Read g (pair b i) x p := by
  constructor
  · rintro ⟨_,_,rfl,h⟩
    exact h
  intro r
  obtain ⟨_,h,_⟩ := read_iff.mp r
  exact ⟨_,h.bounds.1,rfl,r⟩

theorem access_plain (w : Mark W τ t) (a : Mark W τ u) (h : Mark W τ v)
    (k : Mark W τ d) (l : Mark W τ e) :
    Plain W τ (fun z => Read (t z) (pair (u z) (v z)) (d z) (e z)) := by
  simp only [←access]
  refine Plain.existsPart true w ?_
  intro Y υ π m y p
  exact (Plain.pair p (m.pull a) (m.pull h)).and
    (read_test (m.pull w) p (m.pull k) (m.pull l))

theorem negative_iff (H : Gauge W K P G) (h : W.has b) :
    Gamma W K P G φ b i x p ↔ Ordinal b ∧ Here i ∧
      ∀ g, W.has g → Table W K P G φ b g → Read g (pair b i) x p := by
  refine and_congr_right fun o => and_congr_right fun k => ⟨?_,?_⟩
  · rintro ⟨g,u,v,t⟩ q w d
    exact (coherent H h o u w v d o o (.inr rfl) (.inr rfl) k).mp t
  intro s
  obtain ⟨g,l,v⟩ := table H φ h o
  exact ⟨g,l,v,s g l v⟩

theorem gamma_delta (H : Gauge W K P G) (φ : Query)
    (a : Mark W τ u) (h : Mark W τ v) (k : Mark W τ d) (l : Mark W τ e) :
    Delta W 1 τ (fun z => Gamma W K P G φ (u z) (v z) (d z) (e z)) := by
  have s := H.rules
  rintro (_|_)
  · refine s.both ((Plain.ordinal a).grade _ _)
      (s.both ((Plain.mem h (Mark.const H.numbers.omega)).grade _ _) (oneEx ?_))
    intro Y υ π m g t
    exact s.both (table_delta H φ (m.pull a) t false)
      ((access_plain t (m.pull a) (m.pull h) (m.pull k) (m.pull l)).grade _ _)
  have q : Grade W true 1 τ (fun z => Ordinal (u z) ∧ Here (v z) ∧
      ∀ g, W.has g → Table W K P G φ (u z) g → Read g (pair (u z) (v z)) (d z) (e z)) := by
    refine s.both ((Plain.ordinal a).grade _ _)
      (s.both ((Plain.mem h (Mark.const H.numbers.omega)).grade _ _) (oneAll ?_))
    intro Y υ π m g t
    exact ((table_delta H φ (m.pull a) t).imp s
      ((access_plain t (m.pull a) (m.pull h) (m.pull k) (m.pull l)).delta _)) true
  exact q.congr fun _ m => (negative_iff H (a.active m)).symm

#print axioms gamma_delta
end GapStudy.ThreeSort.Local.Obj.Clock
