import GapNext.JInduction

/-! Pure arithmetic transfer of the stronger strict-price condition at every root. -/
namespace GapStudy.GapNext.SpineOrder
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Geo OneY.PairPTO.ACA.Geo.Mixed
open GapStudy.GapNext.Spines
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {n m i j : ℕ}
    {K : Ledger M 1 2} {B : Board N 1} {z : N}


open ACA.Geo.Mixed.Syntax ACA.Transfer Fml
variable {W : ℕ → N → N → Prop} {P : N → Prop}
  {L : Names 1} {R : RawModel W} (J : View L R)

def entryCode (L : Names 1) (m : ℕ) : Fml :=
  let z : E := .app .state (.app .root (.var 0))
  .and (all' 0 (.and (alive L z) (.and (atom L none (Syntax.width z) (Syntax.num m))
    (all' 8 (all' 9 (all' 10 (arr (edge L z 0 (.var 8) (.var 9) (.var 10))
      (ltF L (.var 8) (.var 9)))))))))
    (all' 0 (all' 1 (arr (atom L (some L.child) (.var 0) (.var 1))
      (atom L (some L.step) (.app .state (.var 0)) (.app .state (.var 1))))))

theorem pure_entry (L : Names 1) (m : ℕ) : (entryCode L m).Pure := by
  simp [entryCode,edge,alive,ltF,pure_atom,all',arr,Fml.Pure]

def Entry (J : View L R) (m : ℕ) :=
  (∀ n, StrictInit R.M J.board m (J.state (J.root n))) ∧
  ∀ x y, W L.child x y → W L.step (J.state x) (J.state y)

theorem interpret (σ : ℕ → N) :
    (entryCode L m).Real W P σ ↔ Entry J m := by
  simp (disch:=decide) only [entryCode,Entry,StrictInit,real_all,real_arr,Real,
    real_alive J,real_edge J,real_ltF J,real_eq J,real_test J,val_width,val_num,
    val,Op.act,Function.update_of_ne]
  rfl

theorem transport (h : Transfer standard W P) {S : RawModel standard} (I : View L S)
    (t : I.board.Rules S.M 1 (standard L.step)) (a : Entry I m) :
    J.board.Rules R.M 1 (W L.step) ∧ Entry J m := by
  constructor
  · exact (real_rules J (P:=P) (fun _ => 0) 1).mp
      (h.truth _ (pure_rules L _) (fun σ => (real_rules I σ _).mpr t) _)
  exact (interpret J (P:=P) (fun _ => 0)).mp
    (h.truth _ (pure_entry L _) (fun σ => (interpret I σ).mpr a) _)

#print axioms transport
end GapStudy.GapNext.SpineOrder

