import ZThree.InitialBoard

/-! Invariant at a completed segment of the actual arithmetic
derivation. Its root address and its current tip have the same
high position. The terminal slot bound can be reset from those
facts when the next row needs an exact bound. -/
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
variable {ψ : Query} {q : ℕ}

def Peak (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ : Query)
    (c : Obj D) (a n : M.N) :=
  Arith.Moves.on (digits D t) n a ∧ ∃ d r, sheet d=n ∧ Cert v G θ c r d ∧
    pos d a=c ∧ pos d (tip (digits D t) n)=c

theorem Quiet.peak (x : Quiet t c r d s) (a : Cert v G θ c j s)
    (h : Stem A (sheet d)) (y : Arith.Moves.on A (sheet d) i₀) (b : pos d i₀=c) :
    Peak t v G θ c i₀ (sheet s) :=
  ⟨x.1.joined.numeric.inOld h y,s,j,rfl,a,(x.1.joined.positions _ y).trans b,x.tip_eq⟩

theorem Peak.good (u : Peak t v G θ c i₀ n) (p : Plays t H v θ) (w : W.has c) :
    mem (natObj D (raw A n)) G := by
  obtain ⟨_,d,r,e,h,_,_⟩ := u
  erw [←e];exact h.good p w

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Peak.exact (u : Peak t v G θ c i₀ n) (p : Plays t H v θ) (w : W.has c)
    (b : ¬hot A n (tip A n))
    (y : natObj D (Arith.Moves.slot A n (tip A n))=tag D q) :
    ∃ d, sheet d=n ∧ Cert v G θ c (tag D (q+1)) d ∧ pos d i₀=c ∧ pos d (tip A (sheet d))=c := by
  obtain ⟨_,d,r,rfl,h,k,z⟩ := u
  refine ⟨d,rfl,h.rebound p w (h.basis w) (tag_mem _ _) ?_,k,z⟩
  refine (h.paint p w).room_last H (h.owned H w) (tag_mem _ _) (.inr ⟨z,?_⟩)
    (fun a => (b a).elim)
  erw [y]
  exact next_tag D q

theorem first_peak (E : Arena W K q) {H : Gauge W K P E.G}
    (p : Plays t H v θ) (z : Answers t v E.G θ ψ) (u : v.Enough E.G θ [ψ])
    (m : W.has c) (l : High W K c)
    (g : ASeat A (platform A) 0 1 0 (firstThree A))
    (solved : SeatSolved t v E.G θ .tower (ordinal K) c) :
    Peak t v E.G θ c (tip A (platform A)) (highStart A) := by
  obtain ⟨d,x,d0,b,f⟩ := from_platform E p z u m l
  have a : ASeat A (sheet d) 0 1 0 (firstThree A) := by erw [d0];exact g
  obtain ⟨s,j,y,w⟩ := tower_cert p m x a f b solved (x.basis m) (tag_mem D 2)
    (.inr ⟨rfl,next_tag D 1⟩)
  have h := y.peak j a.live.1.stem a.live.1.stem.top f
  erw [w,d0] at h
  exact h

theorem Peak.triple (u : Peak t v G θ c i₀ n) (p : Plays t H v θ) (w : W.has c)
    (b : Arith.Moves.Triple A n m) (z : LongAt t v G θ c) :
    Peak t v G θ c i₀ (tripled A n m) := by
  obtain ⟨d,rfl,c0,h,d0⟩ := u.exact p w b.cold (q:=1) (by erw [b.slot];rfl)
  obtain ⟨s,j,y,k⟩ := three_cert p w c0 b d0 z (c0.basis w) (tag_mem D 3)
    (.inr ⟨rfl,next_tag D 2⟩)
  have q := y.peak j b.live.1.stem u.1 h
  erw [k] at q
  exact q

#print axioms first_peak
#print axioms Peak.triple

variable {S T : Space D} {q' : ℕ}

theorem Peak.seal (E : Arena W K q') {H : Gauge W K P E.G} [Reports H ψ]
    (u : Peak t v E.G θ (ordinal S) i₀ n) (p : Plays t H v θ) (z : Answers t v E.G θ ψ)
    (b : BSeat A n i₀ j₀ (Arith.number A q) x₀) (f : BlueBridge v E.G θ ψ S T q) :
    Peak t v E.G θ (ordinal S) i₀ (sealedAt A n x₀) := by
  have y : natObj D (Arith.Moves.slot A n (tip A n))=tag D (q+2) := by
    erw [b.tip_cost,Arith.Moves.add_one,Arith.Moves.add_one];rfl
  obtain ⟨d,rfl,c0,h,d0⟩ := u.exact p f.old.present b.cold y
  obtain ⟨s,j,k,w⟩ := f.sealed_cert E p z c0 b d0 h f.old (tag_mem D (q+4))
    (.inr ⟨rfl,next_tag D (q+3)⟩)
  have q := k.peak j b.live.1.stem u.1 h
  erw [w] at q
  exact q

theorem Peak.cross (E : Arena W K q') {H : Gauge W K P E.G} [Reports H ψ]
    (u : Peak t v E.G θ (ordinal S) i₀ n) (p : Plays t H v θ) (z : Answers t v E.G θ ψ)
    (b : OpenRows A n i₀ (Arith.number A q) x₀) (f : BlueBridge v E.G θ ψ S T q) :
    Peak t v E.G θ (ordinal T) (tip A n) (opening A n x₀ (Arith.number A q+1)) := by
  obtain ⟨_,d,r,rfl,c0,h,d0⟩ := u
  obtain ⟨s,j,k,w,l⟩ := f.opening_rows E p z c0 b d0 h
  have m := b.flight.live.1.stem.top
  erw [(promoted_data b.anchor.live.1.stem 0).tip] at m
  refine ⟨(chain_existing b.flight.live m x₀ _).on.mp m,s,_,k,j,w,?_⟩
  erw [←k];exact l

#print axioms Peak.seal
#print axioms Peak.cross
end GapStudy.ThreeSort.Local.Obj.Lab
