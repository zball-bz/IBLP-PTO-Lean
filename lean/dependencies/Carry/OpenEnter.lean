/-
Proofs adapted from BareGap/RulesFormula in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
The root number itself gives the size of the initial price segment. The initial table is transferred for every number.
-/
import Carry.OpenInduction
import OneYTruth.BareGap.Transport

namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {k : ℕ}


namespace Syntax
open Transfer Fml
variable {W : ℕ → N → N → Prop} {P : N → Prop}
variable {L : Names (k+1)} {R : RawModel W} (J : View L R)

def entryF (L : Names (k+1)) : Fml :=
  let z : E := .app .state (.app .root (.var 0))
  .and (all' 0 (.and (alive L z)
    (.and (ltF L (.var 0) (width z))
      (every fun i => all' 8 (all' 9 (all' 10
        (arr (edge L z i (.var 8) (.var 9) (.var 10))
          (.and (ltF L (.var 0) (.var 9))
            (.and (leF L (.var 8) (.var 9))
              (arr (flag (i=Fin.last k)) (ltF L (.var 8) (.var 0))))))))))))
    (all' 0 (all' 1 (arr (atom L (some L.child) (.var 0) (.var 1))
      (atom L (some L.step) (.app .state (.var 0)) (.app .state (.var 1))))))

theorem pure_entry (L : Names (k+1)) : (entryF L).Pure := by
  simp [entryF,edge,alive,ltF,leF,pure_atom,all',arr,Fml.Pure,pure_flag,pure_every]

def InitAll (J : View L R) :=
  (∀ n, J.board.mark (J.state (J.root n)) ∧ n<J.board.width (J.state (J.root n)) ∧
    ∀ i a x y, J.board.edge (J.state (J.root n)) i a x y → Launch.use n i a x) ∧
  ∀ x y, W L.child x y → W L.step (J.state x) (J.state y)

theorem read_entry (σ : ℕ → N) :
    (entryF L).Real W P σ ↔ InitAll J := by
  simp (disch := decide) only [entryF,InitAll,Launch.use,real_all,real_arr,real_every,real_flag,Real,
    real_alive J,real_edge J,real_leF J,real_ltF J,real_test J,val_width,
    val,Op.act,Function.update_of_ne]
  rfl

theorem move_all (h : Transfer standard W P) {S : RawModel standard} (I : View L S)
    (t : I.board.Rules S.M (k+1) (standard L.step)) (a : InitAll I) :
    J.board.Rules R.M (k+1) (W L.step) ∧ InitAll J := by
  constructor
  · exact (real_rules J (P:=P) (fun _ => 0) (k+1)).mp
      (h.truth _ (pure_rules L _) (fun σ => (real_rules I σ _).mpr t) _)
  exact (read_entry J (P:=P) (fun _ => 0)).mp
    (h.truth _ (pure_entry L) (fun σ => (read_entry I σ).mpr a) _)

#print axioms move_all
end Syntax
end OneY.PairPTO.ACA.Geo.Mixed
