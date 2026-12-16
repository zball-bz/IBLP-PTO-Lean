import ZThree.SeatKinds

/-! The whole staircase is appended, with exactly one new mark.
Both kinds of seat use the same bounded postcondition. -/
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
variable {κ : SeatKind} {δ : Obj D}

def SeatSolved (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ : Query)
    (κ : SeatKind) (δ c : Obj D) :=
  ∀ d a u m x, Cert v G θ c (tag D κ.price) d →
    κ.accepts (digits D t) (sheet d) a u m x →
    pos d (tip (digits D t) (sheet d))=c → pos d a=δ → mem (natObj D x) G

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem attach_seat (p : Plays t H v θ) (wc : W.has c)
    (x0 : Cert v G θ c (tag D κ.price) d)
    (a : κ.accepts A (sheet d) i₀ j₀ m x₀)
    (b : pos d (tip A (sheet d))=c) (z : pos d i₀=δ) :
    ∃ s, W.has s ∧ Paint t v s ∧ Seated t κ δ c d s ∧ sheet s=sealedAt A (sheet d) x₀ := by
  obtain ⟨q,v0,h,_,y⟩ := SeatKind.data a
  obtain ⟨s,l,c0,j,h0⟩ := attach_cold p wc x0 (q.silent v0 h)
    ⟨fun n => (((pos_one A).trans_le le_add_self).ne' (q.written.slot.symm.trans n)).elim,fun _ => b⟩
    (by erw [q.written.slot];exact y)
  exact ⟨s,l,c0,⟨j,b,i₀,j₀,m,x₀,a,z,h0⟩,h0⟩

theorem seal_cert (p : Plays t H v θ) (wc : W.has c) (wd : W.has δ)
    (x0 : Cert v G θ c (tag D κ.price) d)
    (a : κ.accepts A (sheet d) i₀ j₀ m x₀)
    (b : pos d (tip A (sheet d))=c) (z : pos d i₀=δ)
    (L : SeatSolved t v G θ κ δ c)
    (up : Workspace v i) (index : Here j) (h : before c i ∨ c=i ∧ mem (tag D κ.price) j) :
    ∃ s, Cert v G θ i j s ∧ Quiet t c (tag D κ.price) d s ∧ sheet s=sealedAt A (sheet d) x₀ := by
  obtain ⟨s,ws,ps,e,h'⟩ := attach_seat p wc x0 a b z
  refine ⟨s,?_,e.1,h'⟩
  refine permit_quiet p up index wc x0 e ws ps h (support_seated κ H v wd wc) ?_ ?_
  · rintro x y q _ _ ⟨f,y0,i,u,m,r,g,z,l⟩
    refine ⟨f,?_⟩
    unfold Good
    erw [l,(SeatKind.data g).1.written.rows]
    exact L _ _ _ _ _ q g y0 z
  rintro x y _ _ _ ⟨_,y0,i,u,m,r,g,z,d0⟩ k u0 q w z0 v0
  have l := q.boundary.gate
  have j0 := q.boundary.supply
  erw [d0] at l j0
  obtain ⟨f,vx,cold,one,_⟩ := SeatKind.data g
  have a' := f.survey l z0.numeric one cold (z0.blue H)
  have renewed := SeatKind.renew g a'
  have b' : pos w (tip A (sheet w))=c := by
    erw [a'.endAt,z0.points _ vx.1.stem.top,y0]
  have z' : pos w (Arith.Moves.φ A k i)=δ := (z0.points _ f.firstEdge.left).trans z
  obtain ⟨s,l0,k0,e',r'⟩ := attach_seat p wc v0 renewed b' z'
  refine ⟨s,l0,k0,e',?_⟩
  erw [d0,r']
  exact a'.step l j0 z0.low

#print axioms seal_cert

theorem tower_cert (p : Plays t H v θ) (wc : W.has c)
    (x0 : Cert v G θ c (tag D 1) d)
    (a : ASeat A (sheet d) i₀ j₀ m x₀)
    (b : pos d (tip A (sheet d))=c) (z : pos d i₀=ordinal K)
    (L : ∀ d a u m x, Cert v G θ c (tag D 1) d →
      ASeat A (sheet d) a u m x → pos d (tip A (sheet d))=c →
      pos d a=ordinal K → mem (natObj D x) G)
    (up : Workspace v i) (index : Here j) (h : before c i ∨ c=i ∧ mem (tag D 1) j) :
    ∃ s, Cert v G θ i j s ∧ Quiet t c (tag D 1) d s ∧ sheet s=sealedAt A (sheet d) x₀ :=
  seal_cert (κ:=.tower) p wc H.force.data.first.1 x0 a b z L up index h

theorem flat_cert (p : Plays t H v θ) (wc : W.has c) {q : ℕ}
    (x0 : Cert v G θ c (tag D (q+3)) d)
    (a : BSeat A (sheet d) i₀ j₀ (Arith.number A q) x₀)
    (b : pos d (tip A (sheet d))=c) (z : pos d i₀=c)
    (L : ∀ d a u x, Cert v G θ c (tag D (q+3)) d →
      BSeat A (sheet d) a u (Arith.number A q) x → pos d (tip A (sheet d))=c →
      pos d a=c → mem (natObj D x) G)
    (up : Workspace v i) (index : Here j) (h : before c i ∨ c=i ∧ mem (tag D (q+3)) j) :
    ∃ s, Cert v G θ i j s ∧ Quiet t c (tag D (q+3)) d s ∧ sheet s=sealedAt A (sheet d) x₀ := by
  refine seal_cert (κ:=.flat q) (m:=Arith.number A q) (j₀:=j₀) p wc wc x0 ⟨a,rfl⟩ b z ?_ up index h
  intro d a u m x e p h l
  change BSeat A (sheet d) a u m x ∧ m=Arith.number A q at p
  exact L d a u x e (p.2 ▸ p.1) h l

#print axioms tower_cert
#print axioms flat_cert
end GapStudy.ThreeSort.Local.Obj.Lab
