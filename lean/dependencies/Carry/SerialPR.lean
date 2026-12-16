/-
Adapted from PairPTO/{ScriptPR,ScriptTree}.lean in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
The free table update replaces the geometric update.
-/
import Carry.Boxes

namespace OneY.PairPTO.Window.Relax.Serial
open Scripts (Cmd Program Box read pack cutB primrec_pack primrec_legal primrec_read primrec_cutB)
variable {α : Type} [Primcodable α]

theorem primrec_moving {D : α → Score} {c u k j i x y : α → Nat}
    (hD : ∀ {a b : α → Nat}, Primrec a → Primrec b → Primrec (fun z => D z (a z) (b z)))
    (hc : Primrec c) (hu : Primrec u) (hk : Primrec k) (hj : Primrec j)
    (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => Price.copy (D z) (c z) (u z) (Prices.cap (k z) (j z) (u z) (i z)) (x z) (y z)) := by
  have gap := Primrec.nat_sub.comp hu hc
  have a := Primrec.nat_sub.comp hx gap
  have b := Primrec.nat_sub.comp hy gap
  have cap := Primrec.ite (Primrec.nat_lt.comp hi hk) hu
    (Primrec.ite (Primrec.eq.comp hi hk) hj (Primrec.const 0))
  have lift {v : α → Nat} (p : Primrec v) : Primrec fun z => Price.liftPrice (c z) (u z) (v z) :=
    Primrec.ite (Primrec.nat_le.comp p hc) p (Primrec.nat_add.comp p gap)
  have seam := Primrec.nat_min.comp (Primrec.nat_min.comp cap (hD hx hu)) (lift (hD hc b))
  exact Primrec.ite (Primrec.nat_lt.comp hy hu) (hD hx hy)
    (Primrec.ite (Primrec.nat_lt.comp hx hc) (hD hx b)
      (Primrec.ite (Primrec.nat_lt.comp hx hu) seam (lift (hD a b))))

theorem primrec_advance {s : α → Nat} {A : α → Box} {q : α → Cmd}
    (hs : Primrec s) (hq : Primrec q) (hA : Primrec A) :
    Primrec fun z => pack (s z) (advance (s z) (q z) (read (A z))) := by
  have c := Primrec.fst.comp hq
  have u := Primrec.fst.comp (Primrec.snd.comp hq)
  have t := Primrec.snd.comp (Primrec.snd.comp hq)
  have k := Primrec.fst.comp t
  have j := Primrec.snd.comp t
  refine primrec_pack (n := fun z => (A z).1 + ((q z).2.1 - (q z).1))
    (D := fun z => update (s z - 1) (read (A z)).2 (q z).1 (q z).2.1 (q z).2.2.1 (q z).2.2.2)
    hs (Primrec.nat_add.comp (Primrec.fst.comp hA) (Primrec.nat_sub.comp u c)) ?_
  have project : Primrec (fun z : ((α × Nat) × Nat) × Nat => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have layer : Primrec (fun z : ((α × Nat) × Nat) × Nat => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)

  simp only [update,ite_apply,Prices.copy,Scores.copy]
  apply Primrec.ite (Primrec.nat_lt.comp layer (Primrec.nat_sub.comp (hs.comp project) (Primrec.const 1)))
  · exact primrec_moving (α := ((α × Nat) × Nat) × Nat)
      (D := fun z => (read (A z.1.1.1)).2 z.1.1.2)
      (fun x y => primrec_read (hA.comp project) layer x y)
      (c.comp project) (u.comp project) (k.comp project) (j.comp project) layer
      (Primrec.snd.comp Primrec.fst) Primrec.snd
  · exact Scripts.primrec_copy (α := ((α × Nat) × Nat) × Nat)
      (D := fun z => (read (A z.1.1.1)).2 z.1.1.2)
      (fun x y => primrec_read (hA.comp project) layer x y)
      (c.comp project) (u.comp project) (k.comp project) (j.comp project) layer
      (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem primrec_fireB {s : α → Nat} {A : α → Option Box} {q : α → Cmd}
    (hs : Primrec s) (hq : Primrec q) (hA : Primrec A) :
    Primrec fun z => fireB (s z) (q z) (A z) := by
  unfold fireB
  apply Primrec.option_bind hA
  apply Primrec₂.mk
  exact Primrec.ite (primrec_legal (hs.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd)
    (Primrec.option_some.comp
      (primrec_advance (hs.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd))
    (Primrec.const none)

theorem primrec_runB {s : α → Nat} {A : α → Option Box} {p : α → List Cmd}
    (hs : Primrec s) (hp : Primrec p) (hA : Primrec A) :
    Primrec fun z => runB (s z) (p z) (A z) :=
  Primrec.list_foldr (h := fun z w => fireB (s z) w.1 w.2) hp hA
    (Primrec₂.mk (primrec_fireB (hs.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)))

theorem primrec_finishB {s a : α → Nat} {A : α → Option Box}
    (hs : Primrec s) (ha : Primrec a) (hA : Primrec A) :
    Primrec fun z => finishB (s z) (a z) (A z) := by
  unfold finishB
  apply Primrec.option_bind ((@Primrec.decode Program _).comp ha)
  apply Primrec₂.mk
  exact primrec_cutB (hs.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
    (primrec_runB (hs.comp Primrec.fst) (Primrec.fst.comp Primrec.snd) (hA.comp Primrec.fst))

theorem primrec_evalB {s : α → Nat} {p : α → List Nat} {A : α → Option Box}
    (hs : Primrec s) (hp : Primrec p) (hA : Primrec A) :
    Primrec fun z => evalB (s z) (p z) (A z) :=
  Primrec.list_foldl (h := fun z w => finishB (s z) w.2 w.1) hp hA
    (Primrec₂.mk (primrec_finishB (hs.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)))

theorem primrec_valid_comp {α : Type} [Primcodable α] {s n : α → Nat} {p : α → List Nat}
    (hs : Primrec s) (hn : Primrec n) (hp : Primrec p) :
    PrimrecPred fun z => (branch (s z)).valid (start (n z)) (p z) := by
  have seed := primrec_pack (D := fun _ => Scores.initial) hs hn
    (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
  have run := primrec_evalB hs hp (Primrec.option_some.comp seed)
  refine (Primrec.eq.comp (Primrec.option_isSome.comp run) (Primrec.const true)).of_eq ?_
  intro z
  rw [valid_iff]
  change (evalB (s z) (p z) ((some (start (n z))).map (pack (s z)))).isSome = true ↔ _
  simp only [evalB_pack, Option.isSome_map]

theorem primrec_valid (s n : Nat) : PrimrecPred ((branch s).valid (start n)) :=
  primrec_valid_comp (Primrec.const s) (Primrec.const n) Primrec.id

theorem uniform_valid :
    PrimrecPred (fun z : Nat × Nat × List Nat => (branch z.1).valid (start z.2.1) z.2.2) :=
  primrec_valid_comp Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

#print axioms uniform_valid
end OneY.PairPTO.Window.Relax.Serial
