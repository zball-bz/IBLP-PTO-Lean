import YNext.ClockRule

/-! Prefix graphs are sets of coded positive answers. To read a
previous answer, test the candidate graph up to its own endpoint.
Only a bounded search through a single set of candidates is used. -/
namespace YNext.Inside.Clock
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical (Axis)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


def record (t : Tick B m) (x : B.O) (z : B.U) :=
  Quad B.V z (GapStudy.ThreeSort.Local.Arith.number B.A t.1.val).val
    (mark B t.2) B.H.omega x.val

theorem single {t u : Tick B m} {x y : B.O} {z : B.U} (a : record t x z) (b : record u y z) :
    t=u ∧ x=y := by
  obtain ⟨⟨p,q⟩,_,w⟩ := Quad.unique a b
  have k := GapStudy.ThreeSort.Local.Arith.number_inj B.A
    (show GapStudy.ThreeSort.Local.Arith.number B.A t.1.val=
      GapStudy.ThreeSort.Local.Arith.number B.A u.1.val from Subtype.ext p)
  exact ⟨Prod.ext (Fin.ext k) (HullTriangle.mark_inj q),Subtype.ext w⟩

theorem record_def {o : Y→Stage B} {x : Y→B.O} {z : Y→B.U}
    (i : Fin m) (a : Term B.H Γ (mark B ∘ o)) (b : Term B.H Γ (slot B ∘ x))
    (c : Term B.H Γ z) :
    Def B.H Γ (fun y => record (i,o y) (x y) (z y)) :=
  Local.quad_small c (Term.const B.H (.old (B.H.num_old (GapStudy.ThreeSort.Local.Arith.number B.A i.val)))) a (Term.const B.H (.old B.H.shared)) b

def scan (B : Case n) (m : ℕ) (g : B.U) : Oracle B m :=
  fun t x => ∃ z, Mem B.V z g ∧ record t x z

theorem scan_def (m : ℕ) {g : Y→B.U} (u : Term B.H Γ g) :
    Known B Γ (fun y => scan B m (g y)) := by
  intro Z Δ π t i o x a b
  let h := Map.fst B.H Δ (id : B.U→B.U)
  exact Local.exists_mem (t.term u)
    (record_def (o:=o ∘ Prod.fst) (x:=x ∘ Prod.fst) i (h.term a) (h.term b)
      (Term.snd B.H _ _))

namespace Program
variable (F : Program B m)

def Has (u : B.U) (t : Tick B m) :=
  ∃ g, Mem B.V g u ∧ F.Pass (scan B m g) t

def pool (u : B.U) : Oracle B m := fun t x =>
  ∃ g, Mem B.V g u ∧ F.Pass (scan B m g) t ∧ scan B m g t x

theorem has_def {u : Y→B.U} (v : Term B.H Γ u) (i : Fin m)
    {o : Y→Stage B} (a : Term B.H Γ (mark B ∘ o)) :
    Def B.H Γ (fun y => F.Has (u y) (i,o y)) := by
  exact Local.exists_mem v (F.pass_def (scan_def m (Term.snd B.H _ id))
    i (o:=o ∘ Prod.fst) (a.fst _))

theorem pool_def {u : Y→B.U} (v : Term B.H Γ u) :
    Known B Γ (fun y => F.pool (u y)) := by
  intro Z Δ π t i o x a b
  have h := scan_def m (Term.snd B.H Δ (id : B.U→B.U))
  exact Local.exists_mem (t.term v)
    ((F.pass_def h i (o:=o ∘ Prod.fst) (a.fst _)).and
     (h _ (Map.refl _ _) i (o ∘ Prod.fst) (x ∘ Prod.fst) (a.fst _) (b.fst _)))

def write (t : Tick B m) (u z : B.U) :=
  ∃ v, Within v t ∧ ∃ x, record v x z ∧ F.step (F.pool u) v x

theorem write_def (t : Tick B m) {u z : Y→B.U} (p : Term B.H Γ u) (v : Term B.H Γ z) :
    Def B.H Γ (fun y => F.write t (u y) (z y)) := by
  let P := fun (i : Fin m) (o : Stage B) (y : Y) =>
    Within (i,o) t ∧ ∃ x, record (i,o) x (z y) ∧ F.step (F.pool (u y)) (i,o) x
  have a : Def B.H Γ (fun y => ∃ i o, P i o y) := by
    refine Def.any B.H (p:=fun i y => ∃ o, P i o y) ?_
    intro i
    let c := Term.snd B.H Γ (mark B)
    let b := Term.snd B.H (up Γ (mark B)) (slot B)
    have l : Term B.H Γ (fun _ => mark B t.2) :=
      Term.const _ (.old (HeadClock.obj B.H t.2).property)
    refine Def.ex (S:=fun p : Y×Stage B => P i p.2 p.1) ?_ (cover B)
    refine (inside (x:=Prod.snd) (y:=fun _ => t.2) i t.1 c (l.fst _)).and ?_
    refine Def.ex (S:=fun p : (Y×Stage B)×B.O => record (i,p.1.2) p.2 (z p.1.1) ∧
      F.step (F.pool (u p.1.1)) (i,p.1.2) p.2) ?_ (Local.olds B.H)
    exact (record_def (o:=Prod.snd ∘ Prod.fst) (x:=Prod.snd) i (c.fst _) b ((v.fst _).fst _)).and
      (F.step_def (F.pool_def ((p.fst _).fst _)) i (o:=Prod.snd ∘ Prod.fst) (x:=Prod.snd)
        (c.fst _) b)
  exact a.congr fun _ => ⟨fun ⟨i,o,d⟩ => ⟨(i,o),d⟩,fun ⟨w,b⟩ => ⟨w.1,w.2,b⟩⟩

end Program

#print axioms Program.write_def
end
end YNext.Inside.Clock
