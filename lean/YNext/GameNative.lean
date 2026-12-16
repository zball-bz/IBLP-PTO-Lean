import YNext.GameHeat

/-! Strict descent for every old row of a growing family except
its last member. The last centre has exactly the old time. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

namespace Native
variable (n₀ : Native T R δ s r k g f)
local notation "N" => countNew B.A k (sheet s)
local notation "Y₀" => familyTable B.A k (sheet s)
local notation "L" => laterRow B.A (sheet f) Y₀
local notation "V₀" => result B.A k (sheet s) (sheet f)
local notation "W₀" => placeAt δ m s (center B.A r)
include n₀


theorem centre (w : ChainMarks δ m f Y₀ i d) (u : i≤N) :
    placeAt δ m d (center B.A (L i))=
      placeAt δ m f (center B.A (Arith.Moves.member B.A k (sheet s) i)) := by
  have q := n₀.grown.scan
  rw [q.actual,placeAt,w.carry _ (q.center_edge u).right];rfl

theorem before (w : ChainMarks δ m f Y₀ i d) (e : i<N) :
    placeAt δ m d (center B.A (L i))<W₀ := by
  have p := n₀.grown.scan
  have y := n₀.got
  have l := n₀.cap.1.center_owner n₀.lawful n₀.cap.2
  have a := y.result.1.strict (p.center_edge e.le).right
    (p.got.icon p.work.central.right).marked (p.earlier e)
  rw [y.moved _ p.work.central.right] at a
  rw [n₀.centre w e.le]
  exact ((rise_ready.mpr ((Moment.owner_le a.le).trans l.le)).lt (rise_ready.mpr l.le)).mpr a

theorem terminal (w : ChainMarks δ m f Y₀ N d) :
    placeAt δ m d (center B.A (L N))=W₀ := by
  have p := n₀.grown.scan
  rw [n₀.centre w le_rfl,p.final_center,placeAt,n₀.got.moved _ p.work.central.right];rfl

theorem prior (z : Game T R) (q : Locked T R δ) (ih : ∀ V, V<W₀ → Heating T R δ V) :
    ∃ d, ChainMarks δ m f Y₀ N d ∧ Clear T R d ∧ Aligned δ m d (L N) := by
  have sc := n₀.grown.scan
  have w := n₀.cap.1.scan n₀.lawful n₀.got sc
  apply traverse n₀.got.result z n₀.grown.build (by rw [sc.actual];exact w)
  intro i l d e t h
  exact h.earlier t z q ih (n₀.before e l)

theorem last (z : Game T R) (q : Locked T R δ) (ih : ∀ V, V<W₀ → Heating T R δ V) :
    ∃ d, Warm T R δ W₀ d ∧ ChainMarks δ m f Y₀ (N+1) d := by
  obtain ⟨h,w,a,b⟩ := n₀.prior z q ih
  have g := n₀.grown
  have p := g.scan
  have v : Cap δ m h (L N) := ⟨b,by rw [w.sheet_eq,p.actual];exact g.terminal.1.cont⟩
  obtain ⟨d,u⟩ := v.install a.1
  have e : slot B.A (sheet h) (center B.A (L N))=0 := by
    rw [w.sheet_eq,p.actual];exact g.terminal.2.1
  exact ⟨d,⟨h,_,a,v,u,e,n₀.terminal w⟩,w.next g.build a.1 le_rfl u⟩

#print axioms before
#print axioms last
end Native
end
end YNext.Inside.Language
