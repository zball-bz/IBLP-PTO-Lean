import GapNext.JPresentation

/-! Script recognition adds only a source mark to the original one-band board.
The initial source inequalities are sharp and include the inert first column.
The argument follows Carry/FreeBoard and its upstream dependencies in
Phyrion1343/WO-PTO-Lean b4dc246 (Apache-2.0, see ../LICENSE-WO-PTO-Lean),
with the strict initial charge convention used throughout this development. -/
namespace GapStudy.GapNext.SpineOrder
open OneY.PairPTO OneY.PairPTO.Window.Relax OneY.PairPTO.Window.Relax.Serial
open OneY.PairPTO.Window.Relax.Priority
open Ordinal
variable {d m n j i k x y z t a l s c u : ℕ} {D E F : Scores}

open ACA ACA.Geo ACA.Geo.Mixed Encodable
open ACA.Geo.Mixed.Standard (unpack num unpack_num)
open Scripts (Cmd Box Program read pack cut cutB cutB_pack legal primrec_read primrec_cutB)

def past (m : ℕ) (p : List ℕ) (q : List Cmd) :=
  runB 2 q (Transcript.run m 0 p)

def tracked (m z : ℕ) := ∃ p q, past m p q = some (unpack z)
def grid (m : ℕ) : Board ℕ (1+0) := {Serial.board 1 0 with mark := tracked m}

theorem width (m n : ℕ) (D : Scores) : (grid m).width (num 1 n D)=n := Serial.width 1 0 n D

theorem shape (m z : ℕ) : (grid m).Shape z := Serial.shape _ _ _

theorem init (m n : ℕ) : (grid m).Init m ((Transcript.machine m).start n) := by
  change (grid m).Init m (num 1 m seed)
  refine ⟨⟨[],[],?_⟩,width _ _ _,shape _ _⟩
  rw [unpack_num]
  rfl

theorem strict_init (v : (grid m).edge ((Transcript.machine m).start n) 0 i x y) :
    i < x ∧ x < y ∧ y < m := by
  change (Serial.board 1 0).edge (num 1 m seed) 0 i x y at v
  obtain ⟨k,p,_,_,a,b,l,t,rfl⟩ := Serial.of_edge v
  have k0 : k=0 := by unfold level at t;split at t <;> simp at t; omega
  subst k
  simp only [seed,if_neg a.ne] at l
  exact ⟨l,a,b⟩

def fact (m : ℕ) (x _ : ℕ) := tracked m x

theorem track_re (m : ℕ) : REPred (fun z : ℕ × ℕ => fact m z.1 z.2) := by
  let p := fun z : ℕ × ℕ => fun w : List ℕ × List Cmd =>
    past m w.1 w.2 = some (unpack z.1)
  have h : PrimrecPred (fun z : (ℕ × ℕ) × List ℕ × List Cmd => p z.1 z.2) := by
    have b := primrec_evalB (α := (ℕ × ℕ) × List ℕ × List Cmd) (Primrec.const 2)
      (Primrec.fst.comp Primrec.snd) (Primrec.const (some (Transcript.initial m 0)))
    exact Primrec.eq.comp (primrec_runB (Primrec.const 2) (Primrec.snd.comp Primrec.snd) b)
      (Primrec.option_some.comp ((Primrec.ofNat Box).comp (Primrec.fst.comp Primrec.fst)))
  exact (Standard.project (p:=p) h).of_eq fun _ =>
    ⟨fun ⟨w,h⟩ => ⟨w.1,w.2,h⟩,fun ⟨a,b,h⟩ => ⟨(a,b),h⟩⟩

#print axioms strict_init
#print axioms track_re
end GapStudy.GapNext.SpineOrder

