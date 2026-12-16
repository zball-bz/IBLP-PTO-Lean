import PanelJoin.Plain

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


open Terms
variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem pair_cert {q : ℕ} (E : Arena W K q) {H : Gauge W K P E.G}
    (p : Plays t H v θ) (wc : W.has c) (x0 : Cert v E.G θ c (tag D 1) d)
    (a : PairRow A (sheet d)) (b : pos d (tip A (sheet d))=c)
    (up : Workspace v i) (index : Here j) (h : before c i ∨ c=i ∧ mem (tag D 1) j) :
    ∃ s, Cert v E.G θ i j s ∧ Quiet t c (tag D 1) d s ∧ sheet s=paired A (sheet d) := by
  obtain ⟨s,ws,ps,e⟩ := attach_two p wc x0 a b
  refine ⟨s,?_,e.1,e.2.2.2⟩
  refine permit_quiet p up index wc x0 e ws ps h
    (support_pairAdded H v wc (Scope.down H.numbers.omega x0.index)) ?_ ?_
  · rintro x y q _ _ ⟨f,g,_,r⟩
    refine ⟨f,?_⟩
    unfold Good
    erw [r,(added g.live (twoRow A (sheet x)) 1 0 0 0).rows]
    exact two_single E p wc q g.reach
  rintro x y _ _ _ ⟨_,g,y0,r⟩ k u q w z v0
  have l := q.boundary.gate
  have j0 := q.boundary.supply
  erw [r] at l j0
  have a' := g.receive l z.numeric
  have b' : pos w (tip A (sheet w))=c := by
    erw [z.numeric.cold g.cold,z.points _ g.live.1.stem.top,y0]
  obtain ⟨s,l0,k0,e'⟩ := attach_two p wc v0 a' b'
  refine ⟨s,l0,k0,e',?_⟩
  erw [r,e'.2.2.2]
  exact g.step l z.numeric j0 z.low

/-- The only input abstracted here is the single-row theorem for a
triple. Its rank after the attachment may be chosen independently. -/
def LongAt (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ : Query)
    (c : Obj D) :=
  ∀ d i, Cert v G θ c (tag D 2) d → Arith.Moves.Triple (digits D t) (sheet d) i →
    pos d (tip (digits D t) (sheet d))=c →
    mem (natObj D (Arith.Moves.append (digits D t) (raw (digits D t) (sheet d))
      (threeRow (digits D t) (sheet d) i))) G

theorem three_cert (p : Plays t H v θ) (wc : W.has c) (x0 : Cert v G θ c (tag D 2) d)
    (a : Arith.Moves.Triple A (sheet d) n) (b : pos d (tip A (sheet d))=c)
    (L : LongAt t v G θ c)
    (up : Workspace v i) (index : Here j) (h : before c i ∨ c=i ∧ mem (tag D 2) j) :
    ∃ s, Cert v G θ i j s ∧ Quiet t c (tag D 2) d s ∧ sheet s=tripled A (sheet d) n := by
  obtain ⟨s,ws,ps,e,h'⟩ := attach_three p wc x0 a b
  refine ⟨s,?_,e.1,h'⟩
  refine permit_quiet p up index wc x0 e ws ps h
    (support_threeAdded H v wc (Scope.down H.numbers.omega x0.index)) ?_ ?_
  · rintro x y q _ _ ⟨f,y0,i,g,r⟩
    refine ⟨f,?_⟩
    unfold Good
    erw [r,(added g.live (threeRow A (sheet x) i) (1+1) 0 0 0).rows]
    exact L _ _ q g y0
  rintro x y _ _ _ ⟨_,y0,i,g,r⟩ k u q w z v0
  have l := q.boundary.gate
  have j0 := q.boundary.supply
  erw [r] at l j0
  have short := z.blue H _ g.edge.right ((zero_bound A _).trans_lt g.edge.lt)
    (g.slot.trans_ne (pos_one A).ne')
  have a' := g.receive l z.numeric short
  have b' : pos w (tip A (sheet w))=c := by
    erw [z.numeric.cold g.cold,z.points _ g.live.1.stem.top,y0]
  obtain ⟨s,l0,k0,e',r'⟩ := attach_three p wc v0 a' b'
  refine ⟨s,l0,k0,e',?_⟩
  erw [r,r']
  exact g.step l z.numeric j0 z.low short

#print axioms pair_cert
#print axioms three_cert

end GapStudy.ThreeSort.Local.Obj.Lab
