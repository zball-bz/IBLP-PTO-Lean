/- Adapted from the shared YNext/ClockPass.lean. This version takes a
common bare head with all positive cuts, without arithmetic truth. -/
import StrongUpper.ClockPool

/-! Any two partial graphs agree on the intersection of their
certified initial segments. This uses only internal induction on a
bounded disagreement test. -/
namespace GapStudy.GapNext.StrongUpper.Clock
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical (Axis)
open scoped Classical
noncomputable section
variable {m : ℕ} {B : Scene}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}

namespace Program
variable (F : Program B m) {g h u v b : B.U} {s t q : Tick B m}


theorem coherent (d : F.Pass (scan B m g) s) (c : F.Pass (scan B m h) t)
    (l : Within q s) (r : Within q t) (x : B.O) : scan B m g q x ↔ scan B m h q x := by
  let P := fun y => Within y s → Within y t → ∀ z, scan B m g y z ↔ scan B m h y z
  have small (i : Fin m) : BoundedDef.Def B.V {mark B} (fun y => P (i,y)) := by
    let Γ : Set (Stage B→B.U) := {mark B,fun _ => g,fun _ => h}
    have f : Term B.H Γ (mark B) := .inl (by simp [Γ])
    let e := Map.fst B.H Γ (slot B)
    have j := Term.snd B.H Γ (slot B)
    have read (w : B.U) (b : (fun _ : Stage B => w)∈Γ) :
        Def B.H (up Γ (slot B)) (fun a => scan B m w (i,a.1) a.2) :=
      scan_def m (show Term B.H Γ (fun _ => w) from .inl b) _ e i _ _ (f.fst _) j
    have ok (z : Tick B m) : Def B.H Γ (fun y => Within (i,y) z) :=
      inside (x:=id) (y:=fun _ => z.2) i _ f
        (Term.const _ (.old (HeadClock.obj B.H z.2).property))
    have a : Def B.H Γ (fun y => P (i,y)) :=
      (ok s).imp ((ok t).imp (((read g (by simp [Γ])).iff (read h (by simp [Γ]))).all
        (Local.olds B.H)))
    refine a.forget.comp id ?_
    rintro _ (rfl|rfl|e)
    · exact .inl rfl
    · exact .const _
    change _=_ at e;rw [e];exact .const _
  suffices z : ∀ y, P y from z q l r x
  apply induct P small
  intro y ih a b x
  rw [d y a x,c y b x]
  exact F.agree (fun v e => ih _ e (e.combine a).sub (e.combine b).sub) x

theorem restrict {R : Oracle B m} (h : F.Pass R s) (l : Within t s) : F.Pass R t :=
  fun _ b => h _ (b.trans l)

theorem pool_iff (d : F.Pass (scan B m g) s) (e : Mem B.V g u) (h : Within t s) (x : B.O) :
    F.pool u t x ↔ scan B m g t x := by
  constructor
  · rintro ⟨q,_,c,b⟩
    exact (F.coherent c d (Within.refl _) h x).mp b
  exact fun b => ⟨g,e,F.restrict d h,b⟩

theorem correct (a : F.Has u t) (x : B.O) : F.pool u t x ↔ F.step (F.pool u) t x := by
  obtain ⟨g,e,r⟩ := a
  rw [F.pool_iff r e (Within.refl _) x,r _ (Within.refl _) x]
  exact F.agree (fun _ l y => (F.pool_iff r e l.sub y).symm) _

theorem transfer (j : F.Has u t) (l : ∀ x, Mem B.V x u → Mem B.V x v) : F.Has v t := by
  obtain ⟨g,e,a⟩ := j
  exact ⟨_,l _ e,a⟩

theorem certify {Y : B.U} (past : ∀ v, Before v t → F.Has u v)
    (space : ∀ (v : Tick B m) x, ∃ z, Mem B.V z Y ∧ record v x z)
    (built : ∀ z, Mem B.V z g ↔ Mem B.V z Y ∧ F.write t u z) :
    F.Pass (scan B m g) t := by
  have same (v : Tick B m) (l : Within v t) (x : B.O) :
      scan B m g v x ↔ F.step (F.pool u) v x := by
    constructor
    · rintro ⟨z,b,j⟩
      obtain ⟨_,w,_,y,h,a⟩ := (built z).mp b
      obtain ⟨rfl,rfl⟩ := single j h
      exact a
    intro a
    obtain ⟨z,b,j⟩ := space v x
    exact ⟨z,(built _).mpr ⟨b,_,l,_,j,a⟩,j⟩
  intro v l x
  rw [same v l]
  apply F.agree _ x
  intro w h y
  have p := h.combine l
  rw [same _ p.sub,F.correct (past _ p)]

end Program
#print axioms Program.coherent
#print axioms Program.certify
end
end GapStudy.GapNext.StrongUpper.Clock
