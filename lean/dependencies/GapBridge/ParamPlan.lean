import GapBridge.ParamSentence

/-!
# The fair plan is primitive recursive jointly in band bound and stage

The cut and physical position calculations generalize
OneYTruth/OmegaPTO/FairStagePR.lean of Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Fair.Code
open Keys OneY.PairPTO
open scoped Classical

variable {B : Type} [Primcodable B] {r t x : B → ℕ}

theorem uniform_cut (K : ℕ) (hr : Primrec r) (ht : Primrec t) :
    Primrec fun z => (event K (r z) (t z)).c := by
  have a := Source.Code.primrec_schedule.comp ht
  have i := Primrec.fst.comp a
  have v := (primrec_unpack K).comp (Primrec.fst.comp (Primrec.snd.comp a))
  have y := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have z := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have h := (uniform K).comp hr ht
  have p := (pr_enabled h i v y z).of_eq (fun _ => enabled_data)
  refine (Primrec.ite p (pr_pos.comp h y) (pr_pos.comp h (Primrec.const 0))).of_eq ?_
  intro u
  let m := t u
  let b := r u
  let f := Source.schedule m
  change (if (atTime K b m).Held f.k (unpack K f.p) f.c f.u then
    pos (data (atTime K b m)) f.c else pos (data (atTime K b m)) 0) = (event K b m).c
  unfold event choose
  split
  · next h => exact pos_data h.1
  · exact pos_data (run K b m).pulse.1

theorem uniform_physical (K : ℕ) (hr : Primrec r) (ht : Primrec t) (hx : Primrec x) :
    Primrec fun z => (atTime K (r z) (t z)).pos (x z) := by
  have pred := Primrec.nat_sub.comp ht (Primrec.const 1)
  have u := uniform_cut K hr pred
  have v := Primrec.fst.comp ((uniform K).comp hr pred)
  have h := (uniform K).comp hr ht
  refine (Primrec.ite (Primrec.nat_lt.comp hx (Primrec.fst.comp h))
    (pr_pos.comp h hx) (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) hx
      (Primrec.nat_add.comp u (Primrec.nat_sub.comp hx v)))).of_eq ?_
  intro z
  generalize r z = a
  generalize t z = m
  generalize x z = i
  by_cases l : i < (atTime K a m).n
  · exact (if_pos l).trans (pos_data l)
  rw [if_neg (show ¬ i < (data (atTime K a m)).1 from l)]
  cases m with
  | zero => rfl
  | succ m =>
    have t : ¬ i < (atTime K a m).n := fun e => l (e.trans (event _ _ _).grows)
    exact (if_neg (Nat.succ_ne_zero m)).trans (if_neg t).symm

end OmegaY.PTO.Fair.Code

namespace OmegaY.PTO.Gap.Param
open OneY.PairPTO OneY.PairPTO.ACA Geo Sentence Sentence.Local
open scoped Fair.Code
noncomputable section

def width (K x : ℕ) := (stages K x.unpair.1).width x.unpair.2
def position (K x : ℕ) :=
  (stages K x.unpair.1).pos x.unpair.2.unpair.1 x.unpair.2.unpair.2
def stageEdge (K t z : ℕ) :=
  (stages K t.unpair.1).edge t.unpair.2 z.unpair.1 z.unpair.2.unpair.1
    z.unpair.2.unpair.2.unpair.1 z.unpair.2.unpair.2.unpair.2

theorem width_pr (K : ℕ) : Primrec (width K) :=
  Primrec.fst.comp ((Fair.Code.uniform K).comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair))

theorem position_pr (K : ℕ) : Primrec (position K) :=
  Fair.Code.uniform_physical K (Primrec.fst.comp Primrec.unpair)
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

theorem edge_pr (K : ℕ) : PrimrecRel (stageEdge K) := by
  have t := Primrec.unpair.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have d := Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have e := Primrec.unpair.comp (Primrec.snd.comp d)
  have f := Primrec.unpair.comp (Primrec.snd.comp e)
  have st := (Fair.Code.uniform K).comp (Primrec.fst.comp t) (Primrec.snd.comp t)
  refine (Fair.Code.pr_lookup st (Primrec.fst.comp d)
    ((numericKey_pr K).comp (Primrec.fst.comp e)) (Primrec.fst.comp f) (Primrec.snd.comp f)).of_eq ?_
  intro x
  rw [Fair.Code.read_eq]
  rfl

end
#print axioms edge_pr
#print axioms position_pr
end OmegaY.PTO.Gap.Param
