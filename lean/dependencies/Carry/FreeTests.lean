/-
Adapted from BareGap/Effective.lean in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
The numerical tests observe every admissible root, including non-ancestors.
-/
import Carry.FreeTrace
import OneYTruth.BareGap.Effective

namespace OneY.PairPTO.Window.Relax.Serial
open ACA ACA.Geo ACA.Geo.Mixed
open ACA.Geo.Mixed.Standard (unpack num unpack_num)
open Scripts (Cmd Box Program read pack cut cutB cutB_pack legal primrec_read primrec_cutB)
open Encodable
variable {d m n z t l h c u j k : ℕ} {D : Scores}

open scoped Classical
open ACA.Geo.Mixed.Standard (project)

theorem width_pr (d m : ℕ) : Primrec (board d m).width := Primrec.fst.comp (Primrec.ofNat Box)

def marked (d m : ℕ) (x _ : ℕ) := mark d m x

theorem mark_re (d m : ℕ) :
    REPred (fun z : ℕ × ℕ => marked d m z.1 z.2) := by
  let p := fun z : ℕ × ℕ => fun w : List ℕ × List Cmd =>
    trace d m w.1 w.2 = some (unpack z.1)
  have h : PrimrecPred (fun z : (ℕ × ℕ) × List ℕ × List Cmd => p z.1 z.2) := by
    let s := d+1
    have b := primrec_evalB (α := (ℕ × ℕ) × List ℕ × List Cmd) (Primrec.const s)
      (Primrec.fst.comp Primrec.snd) (Primrec.const (some (Sort.initial s m)))
    exact Primrec.eq.comp (primrec_runB (Primrec.const s) (Primrec.snd.comp Primrec.snd) b)
      (Primrec.option_some.comp ((Primrec.ofNat Box).comp (Primrec.fst.comp Primrec.fst)))
  exact (project (p := p) h).of_eq fun _ =>
    ⟨fun ⟨w,h⟩ => ⟨w.1,w.2,h⟩,fun ⟨a,b,h⟩ => ⟨(a,b),h⟩⟩

def tasks (d : ℕ) (x y : ℕ) := work d x y.unpair.1 y.unpair.2

theorem work_re (d : ℕ) :
    REPred (fun z : ℕ × ℕ => tasks d z.1 z.2) := by
  let p := fun z : ℕ × ℕ => fun w : List Cmd × ℕ =>
    w.1.length = z.2.unpair.2 ∧
    cutB (d+1) w.2 (runB (d+1) w.1 (some (unpack z.1))) = some (unpack z.2.unpair.1)
  have h : PrimrecPred (fun z : (ℕ × ℕ) × List Cmd × ℕ => p z.1 z.2) := by
    have u := Primrec.unpair.comp (Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := List Cmd × ℕ)))
    have f := Primrec.fst.comp (Primrec.snd (α := ℕ × ℕ) (β := List Cmd × ℕ))
    have g := primrec_runB (Primrec.const (d+1)) f
      (Primrec.option_some.comp ((Primrec.ofNat Box).comp (Primrec.fst.comp Primrec.fst)))
    exact (Primrec.eq.comp (Primrec.list_length.comp f) (Primrec.snd.comp u)).and
      (Primrec.eq.comp (primrec_cutB (Primrec.const (d+1)) (Primrec.snd.comp Primrec.snd) g)
        (Primrec.option_some.comp ((Primrec.ofNat Box).comp (Primrec.fst.comp u))))
  exact (project (p := p) h).of_eq fun _ =>
    ⟨fun ⟨w,h⟩ => ⟨w.1,w.2,h⟩,fun ⟨a,b,h⟩ => ⟨(a,b),h⟩⟩

def fact {d m : ℕ} (i : Fin (d+m)) (z w : ℕ) :=
  (board d m).edge z i w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2

theorem edge_pr (d m : ℕ) (i : Fin (d+m)) : PrimrecRel (fact (d := d) (m := m) i) := by
  have b := (Primrec.ofNat Box).comp (Primrec.fst (α := ℕ) (β := ℕ))
  have t := Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have u := Primrec.unpair.comp (Primrec.snd.comp t)
  have a := Primrec.fst.comp t
  have x := Primrec.fst.comp u
  have y := Primrec.snd.comp u

  let k := min i.val d
  have q : Primrec (fun z : ℕ × ℕ => price i z.2.unpair.1) := by
    unfold price;split
    · exact a
    exact Primrec.const _
  have r : Primrec (fun z : ℕ × ℕ => addr d k (price i z.2.unpair.1)) := by
    unfold addr;split
    · exact q
    exact Primrec.const _
  exact (Primrec.nat_le.comp a x).and ((Primrec.nat_lt.comp x y).and
    ((Primrec.nat_lt.comp y (Primrec.fst.comp b)).and ((Primrec.nat_le.comp q x).and
    ((Primrec.eq.comp a r).and (Primrec.nat_lt.comp q (primrec_read b (Primrec.const k) x y))))))

#print axioms mark_re
#print axioms edge_pr
end OneY.PairPTO.Window.Relax.Serial
