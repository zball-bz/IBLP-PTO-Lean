import YNext.MultiInduction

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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {u₀ z₀ : Y→B.U} {r₀ t₀ : Y→Index B m}
variable {a₀ b₀ : Moment B m} {s t p : Index B m} {R S : Table B m}
variable {A C : Y→Table B m}

namespace Script
variable (F : Script B m) {g h l u v : B.U}


theorem coherent (d : F.Pass (scan B m g) s) (c : F.Pass (scan B m h) t)
    (a : Active a₀) (l : a₀.index≤s) (r : a₀.index≤t) (x : B.O) :
    scan B m g a₀ x ↔ scan B m h a₀ x := by
  let P := fun y : Moment B m => Active y → y.index≤s → y.index≤t →
    ∀ z, scan B m g y z ↔ scan B m h y z
  have small : InternalTest P := by
    intro Y Γ i w b
    refine w.active.imp ((w.index.le (Local.Var.const s)).imp
      ((w.index.le (Local.Var.const t)).imp ?_))
    refine everyO ?_
    let q := Map.fst B.H Γ (Clock.slot B)
    have f := Term.snd B.H Γ (Clock.slot B)
    exact (scan_known m (b g) _ q _ Prod.snd (w.comp q) f).iff
      (scan_known m (b h) _ q _ Prod.snd (w.comp q) f)
  suffices z : ∀ y, P y from z a₀ a l r x
  apply induction small
  intro y ih active v w z
  rw [d y active v z,c y active w z]
  exact F.refer 3 _ (fun q l e => ih q ((time_index _ _).mpr (.inl e))
    l (e.le.trans v) (e.le.trans w)) _

theorem restrict {R : Table B m} (h : F.Pass R s) (l : t≤s) : F.Pass R t :=
  fun _ h₀ b => h _ h₀ (b.trans l)

theorem pool_iff (d : F.Pass (scan B m g) s) (e : Mem B.V g u)
    (a : Active a₀) (h : a₀.index≤s) (x : B.O) :
    F.pool u a₀ x ↔ scan B m g a₀ x := by
  constructor
  · rintro ⟨q,_,c,b⟩
    exact (F.coherent c d a le_rfl h x).mp b
  exact fun b => ⟨g,e,F.restrict d h,b⟩

theorem correct (a : Active a₀) (v : F.Has u a₀.index) (x : B.O) :
    F.pool u a₀ x ↔ F.step (F.pool u) a₀ x := by
  obtain ⟨g,e,r⟩ := v
  rw [F.pool_iff r e a le_rfl x,r _ a le_rfl x]
  exact F.refer 3 _ (fun _ h l y => (F.pool_iff r e h l.le y).symm) _

theorem transfer (j : F.Has u t) (l : ∀ x, Mem B.V x u → Mem B.V x v) : F.Has v t := by
  obtain ⟨g,e,a⟩ := j
  exact ⟨_,l _ e,a⟩

theorem certify {Y : B.U} (past : ∀ v, RowRec.Stacked.Live v → v<t → F.Has u v)
    (space : ∀ s : B.O, Mem B.V s.val Y)
    (built : ∀ z, Mem B.V z g ↔ Mem B.V z Y ∧ F.write t u z) :
    F.Pass (scan B m g) t := by
  have same (v : Moment B m) (e : Active v) (l : v.index≤t) (x : B.O) :
      scan B m g v x ↔ F.step (F.pool u) v x := by
    constructor
    · intro b
      obtain ⟨_,w,_,_,y,h,a⟩ := (built _).mp b
      obtain ⟨rfl,rfl⟩ := code_single h
      exact a
    intro a
    exact (built _).mpr ⟨space _,v,e,l,x,rfl,a⟩
  intro v e l x
  rw [same v e l]
  refine F.refer 3 v ?_ x
  intro w a h y
  have p := h.trans_le l
  rw [same _ a p.le,F.correct a (past _ a p)]

end Script
#print axioms Script.coherent
#print axioms Script.certify
end
end YNext.Inside.Language.Multi
