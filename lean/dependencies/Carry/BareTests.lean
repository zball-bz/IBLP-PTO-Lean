/-
Some proof steps adapted from Gap/BoundedSep in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareScan

/-! Bounded tests on a variable search set. We need no assertion
that every object of the common bound comes from a level. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r t u v w x y z : U}


open Parse EdgeCode Levels.History
variable {p' a' i' j' t' h' d' : X → U}
def checkAt (V : ℕ → U → U → Prop) (p : U) (φ : Formula) (s : ℕ → U) :=
  Sat V (HeadTest.form φ) (fun i => if i=13 then p else if i=0 then s 0
    else if i=8 then s 1 else s (i-16))

theorem check_eq {φ : Formula} (m : Matrix false φ) (s : ℕ → Inside V p) :
    checkAt V p φ (fun i => (s i).val) ↔ Sat (inner V p) φ s := by
  unfold checkAt
  apply form_inner m rfl
  intro i
  by_cases u : i=0
  · subst i; rfl
  by_cases v : i=1
  · subst i; rfl
  simp (disch := omega) [HeadTest.slot,u,v]

theorem check_def (hp : Term Γ p') (φ : Formula) (s : ℕ → X → U) (e : ∀ n, Term Γ (s n)) :
    Def V Γ (fun x => checkAt V (p' x) φ (fun n => s n x)) := by
  let y (i : ℕ) := if i=13 then p' else if i=0 then s 0 else if i=8 then s 1 else s (i-16)
  have k (i : ℕ) : Term Γ (y i) := by
    unfold y; split_ifs <;> first | exact hp | exact e _
  apply (Def.apply (HeadTest.small φ) y k).congr
  intro x
  unfold checkAt
  apply Iff.of_eq
  congr 1
  funext i
  unfold y; split_ifs <;> rfl

def RoomFor (H : HeadData V) (p : U) :=
  Head.Trans V p ∧ PacketTower.Below V H.carrier p ∧ Mem V H.height p

theorem RoomFor.omega (l : RoomFor H p) : Mem V H.omega p :=
  l.2.1 _ ((H.old _).mp H.shared)

theorem RoomFor.syn (l : RoomFor H p) : Inside.Syntax V p :=
  Inside.contains_head H l.1 l.omega fun b => l.2.1 _ ((H.old _).mp b.property)

theorem room_def (H : HeadData V) (u : Term Γ p') :
    Def V Γ (fun x => RoomFor H (p' x)) :=
  (trans_set u).and ((PacketTower.sub (Term.const _) u).and (Def.mem (Term.const _) u))

def ReadAt (H : HeadData V) (p i j t : U) :=
  RoomFor H p ∧ Mem V i p ∧ Mem V j p ∧ Mem V t p ∧ Present V p H.height i j t

def LogAt (H : HeadData V) (p t h d : U) :=
  RoomFor H p ∧ Mem V t p ∧ Mem V h p ∧ Mem V d p ∧ Runs V t h d

def Keeps (H : HeadData V) (p i j t : U) :=
  ReadAt H p i j t ∧ ∃ h, Mem V h p ∧ ∃ d, Mem V d p ∧ LogAt H p t h d

theorem read_def (H : HeadData V) (u : Term Γ p') (b : Term Γ i')
    (c : Term Γ j') (f : Term Γ t') :
    Def V Γ (fun x => ReadAt H (p' x) (i' x) (j' x) (t' x)) := by
  let inputs (n : ℕ) := if n=17 then fun _ : X => H.height else if n=23 then i'
    else if n=29 then j' else t'
  have l (n : ℕ) : Term Γ (inputs n) := by
    unfold inputs; split_ifs <;> first | assumption | exact Term.const _
  refine ((room_def H u).and ((Def.mem b u).and ((Def.mem c u).and
    ((Def.mem f u).and (check_def u initialChart inputs l))))).congr ?_
  intro x
  unfold ReadAt
  refine and_congr_right fun r => and_congr_right fun mi => and_congr_right fun mj =>
    and_congr_right fun mt => ?_
  let A : Inside V (p' x) := ⟨_,r.2.2⟩
  let I : Inside V (p' x) := ⟨_,mi⟩
  let J : Inside V (p' x) := ⟨_,mj⟩
  let T : Inside V (p' x) := ⟨_,mt⟩
  let σ (n : ℕ) := if n=17 then A else if n=23 then I else if n=29 then J else T
  have eq : (fun n => inputs n x) = (fun n => (σ n).val) := by
    funext n; unfold inputs σ; split_ifs <;> rfl
  rw [eq,check_eq prefixM σ]
  unfold Sat
  rw [chart_real]
  exact local_iff H r.1 r.omega A I J T

theorem log_def (H : HeadData V) (u : Term Γ p') (b : Term Γ t')
    (c : Term Γ h') (f : Term Γ d') :
    Def V Γ (fun x => LogAt H (p' x) (t' x) (h' x) (d' x)) := by
  let inputs (n : ℕ) := if n=0 then t' else if n=1 then h' else d'
  have l (n : ℕ) : Term Γ (inputs n) := by unfold inputs; split_ifs <;> assumption
  refine ((room_def H u).and ((Def.mem b u).and ((Def.mem c u).and
    ((Def.mem f u).and (check_def u (Levels.history Truth.checks) inputs l))))).congr ?_
  intro x
  unfold LogAt
  refine and_congr_right fun r => and_congr_right fun mi => and_congr_right fun mj =>
    and_congr_right fun mt => ?_
  let I : Inside V (p' x) := ⟨_,mi⟩
  let J : Inside V (p' x) := ⟨_,mj⟩
  let T : Inside V (p' x) := ⟨_,mt⟩
  let σ (n : ℕ) := if n=0 then I else if n=1 then J else T
  have eq : (fun n => inputs n x) = (fun n => (σ n).val) := by
    funext n; unfold inputs σ; split_ifs <;> rfl
  rw [eq,check_eq (Levels.Syntax.history_matrix _) σ]
  unfold Sat
  rw [Levels.history_real (Truth.checked _)]
  exact Inside.history H r.1 r.omega r.syn I J T

theorem keeps_def (H : HeadData V) (u : Term Γ p') (b : Term Γ i')
    (c : Term Γ j') (f : Term Γ t') :
    Def V Γ (fun x => Keeps H (p' x) (i' x) (j' x) (t' x)) :=
  (read_def H u b c f).and (exists_mem u (exists_mem (u.fst id)
    (log_def H ((u.fst id).fst id) ((f.fst id).fst id) ((Term.snd _ _).fst id) (Term.snd _ _))))

#print axioms keeps_def
end OmegaY.PTO.Gap.Thin.Bare.Reglue
