import YNext.MultiRound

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


def stampCode (a : Moment B m) (x : B.O) := box (packet a) x

theorem code_single {x y : B.O} (e : (stampCode a₀ x).val=(stampCode b₀ y).val) :
    a₀=b₀ ∧ x=y := by
  have h : box (packet a₀) x=box (packet b₀) y := Subtype.ext e
  exact ⟨packet_inj (box_same h).1,(box_same h).2⟩

def scan (B : Case n) [Dimension B] (m : ℕ) (z : B.U) : Table B m :=
  fun a x => Mem B.V (stampCode a x).val z

theorem scan_known (m : ℕ) (p : Term B.H Γ z₀) :
    Knows B Γ (fun y => scan B m (z₀ y)) := by
  intro Z Δ π e t x u v
  exact useObj (code_box (send u) (object v)) (P:=fun w => Mem B.V w.2.val (z₀ (π w.1)))
    (Def.mem (Term.snd _ _ _) ((e.term p).fst _))

namespace Script
variable (F : Script B m)

def Pass (R : Table B m) (s : Index B m) :=
  ∀ a, Active a → a.index≤s → ∀ x, R a x ↔ F.step R a x

def Has (u : B.U) (s : Index B m) :=
  ∃ g, Mem B.V g u ∧ F.Pass (scan B m g) s

def pool (u : B.U) : Table B m :=
  fun a x => ∃ g, Mem B.V g u ∧ F.Pass (scan B m g) a.index ∧ scan B m g a x

theorem pass_def (k : Knows B Γ A) (h : Local.Var B.H Γ r₀) :
    Def B.H Γ (fun y => F.Pass (A y) (r₀ y)) := by
  refine allMoment ?_
  intro Z Δ π q b v
  refine v.active.imp ((v.index.le (h.comp q)).imp ?_)
  refine everyO ?_
  let a := Map.fst B.H Δ (Clock.slot B)
  have t := Term.snd B.H Δ (Clock.slot B)
  exact (k _ (q.trans a) _ Prod.snd (v.comp a) t).iff
    (F.known_round k 3 _ (q.trans a) _ Prod.snd (v.comp a) t)

theorem has_def (a : Term B.H Γ u₀) (h : Local.Var B.H Γ r₀) :
    Def B.H Γ (fun y => F.Has (u₀ y) (r₀ y)) :=
  Local.exists_mem a (F.pass_def (scan_known m (Term.snd B.H Γ id))
    (h.comp (Map.fst B.H Γ (id : B.U→B.U))))

theorem pool_def (a : Term B.H Γ u₀) : Knows B Γ (fun y => F.pool (u₀ y)) := by
  intro Z Δ π q b x t l
  let g := Map.fst B.H Δ (id : B.U→B.U)
  have e := scan_known m (Term.snd B.H Δ (id : B.U→B.U))
  exact Local.exists_mem (q.term a)
    ((F.pass_def e (t.index.comp g)).and
      (e _ (Map.refl _ _) _ (x ∘ Prod.fst) (t.comp g) (g.term l)))

def write (s : Index B m) (u z : B.U) :=
  ∃ a, Active a ∧ a.index≤s ∧ ∃ x, (stampCode a x).val=z ∧ F.step (F.pool u) a x

theorem write_def (s : Index B m) (p : Term B.H Γ u₀) (v : Term B.H Γ z₀) :
    Def B.H Γ (fun y => F.write s (u₀ y) (z₀ y)) := by
  refine exMoment ?_
  intro Z Δ π e a r
  refine r.active.and ((r.index.le (Local.Var.const _)).and ?_)
  refine someO ?_
  let q := Map.fst B.H Δ (Clock.slot B)
  have h : Term B.H (up Δ (Clock.slot B)) (Clock.slot B ∘ (Prod.snd : Z×B.O→B.O)) :=
    Term.snd _ _ _
  have t := e.trans q
  have eq := useObj (code_box (send (r.comp q)) (object h))
    (P:=fun w => w.2.val=z₀ (π w.1.1)) (Def.eq (Term.snd B.H _ _) ((t.term v).fst _))
  exact eq.and (F.known_round (F.pool_def p) 3 _ t _ Prod.snd (r.comp q) h)

end Script
#print axioms Script.write_def
end
end YNext.Inside.Language.Multi
