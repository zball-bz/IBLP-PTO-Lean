import YNext.MultiSoloFields

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)
variable {A C : Key B} {b : Fin (m+1)} {d₀ : ℕ}

open Arith.Moves.Siblings


omit [Dimension B] in
theorem cluster_single (t : Plant d₀ B.A (sheet s) i)
    (p : sheet d=cluster d₀ B.A (sheet s) i) : Single d := by
  have w := Siblings.written t.1.live i d₀
  have h : 0<nxt B.A (sheet s) := (zero_bound _ _).trans_lt (lt_succ.mpr le_rfl)
  exact ⟨by rw [p,w.endAt];exact h,
    by rw [p,w.endAt];exact fun h => w.start.mp h rfl,
    by rw [p];exact added_cold t.1 d₀,by rw [p,w.endAt];exact w.slot⟩

theorem KeptBlock.end_single (h : KeptBlock m s r j d) (t : Literal B.A r)
    (p : Single s) (q : Lawful m s) :
    Single d ∧ stamp m d (tip B.A (sheet d))=stamp m s (tip B.A (sheet s)) := by
  have f := h.1.last t (fun h => (p.idle h).elim)
  have v := h.1.point q.stem.top
  refine ⟨⟨?_,?_,h.cold p.idle,?_⟩,?_⟩
  · rw [f]
    exact (zero_bound _ _).trans_lt (h.1.strict q.stem.root q.stem.top p.pos)
  · rw [f];exact mt v.start.mp p.cont
  · rw [f];exact v.slot.trans p.red
  rw [f];exact h.2 _ q.stem.top

theorem leaf_pivot (v : Plant (d₀+1) B.A (sheet s) i)
    (t : sheet d=cluster d₀ B.A (sheet s) i) (l : Added s d U)
    (y : ¬start B.A (sheet s) i) (j : B.N)
    (h : KeptBlock m d (control d₀ B.A (sheet s) i) j f)
    (p : Gate B.A (block B.A (sheet d) (control d₀ B.A (sheet s) i) j) (sheet d)) :
    let r := control d₀ B.A (sheet s) i
    let k := block B.A (sheet d) r j
    Supply B.A k (sheet d) (sheet f) ∧ Single f ∧ stamp m f (tip B.A (sheet f))=U ∧
      tip B.A (sheet f)=φ B.A k i := by
  have a := v.1
  have e := l.step.keep a.live.1.stem a.edge
  have g := h.1
  rw [t] at g p
  have u := v.supply y g p
  obtain ⟨b,c⟩ := h.end_single (control_low ..).1 (cluster_single v.previous t) l.legal
  rw [←t] at u
  refine ⟨u,b,c.trans l.tip,?_⟩
  rw [u.endAt,blockP (control_low ..).1,(control_low ..).2.1,e.qeq]

#print axioms leaf_pivot
end
end YNext.Inside.Language.Multi
