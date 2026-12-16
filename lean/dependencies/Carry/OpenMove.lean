/-
Proofs adapted from BareGap/Transport and BareGap/Assemble in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Transfer the unrestricted board and its actual root numeral in one application.
-/
import Carry.OpenEnter
import Carry.OpenTests
import Carry.Fibres

namespace OneY.PairPTO.Window.Relax.Serial.Wide
open ACA ACA.Geo ACA.Geo.Mixed Encodable
open ACA.Geo.Mixed.Standard (unpack num unpack_num)
open Scripts (Cmd Box Program read pack read_pack cut cutB cutB_pack legal primrec_read primrec_cutB)
variable {d m n z t l h c u i j k x y a p : ℕ} {D : Scores}

open ACA ACA.Geo ACA.Geo.Mixed ACA.Geo.Mixed.Syntax
open ACA.Transfer
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin ACA.Second Calibration
variable {N : Type} [LinearOrder N] [Zero N] {d : ℕ}
  {W : ℕ → N → N → Prop} {P : N → Prop}
theorem wide_board_eq {L : Names (d+1)} (I : View L RawModel.standardModel)
    (a : I.width = (Wide.board d).width)
    (b : standard L.mark = Wide.alive d)
    (c : ∀ i, standard (L.edge i) = Wide.fact i)
    (e : standard L.work = Wide.tasks d) :
    I.board = Wide.board d := by
  unfold View.board
  rw [a,b,e]
  have t : RawModel.standardModel.pair = Nat.pair := rfl
  simp only [t,c,Wide.fact,Wide.tasks,Nat.unpair_pair]
  rfl

theorem begin {L : Names (d+1)} (I : View L RawModel.standardModel)
    (p : I.board = Wide.board d)
    (q : I.root = Sort.root (d+1)) (t : I.state = Wide.record (d+1))
    (c : standard L.child = Sort.Child (d+1))
    (e : standard L.step = advance d) : InitAll I := by
  unfold InitAll
  rw [p,q,t,c,e]
  constructor
  · intro n
    have a : Sort.width (d+1) (Sort.root (d+1) n)=n := by
      simp [Sort.width,Sort.root,KB.Branching.root]
    have b : (Sort.machine (d+1)).state (Sort.root (d+1) n)=(Sort.machine (d+1)).start n :=
      (Sort.machine (d+1)).begin_at n
    simp only [Wide.record,a,b]
    have v := Wide.init d n
    exact ⟨v.1,v.2.1,v.2.2.2⟩
  intro x y h
  simp only [advance,Wide.record,unpack_state]
  exact ⟨h.1,(Sort.machine (d+1)).sound h⟩

theorem all (h : Transfer standard W P) (R : RawModel W)
    {K : Ledger R.M (d+1) (d+2)} (p : Launch K) :
    TI R.M (W (Bare.Free.orderCode (d+1))) := by
  obtain ⟨wi,widthN,wa,wb,_⟩ := h.unary (Wide.width_pr d)
  obtain ⟨si,stateN,sa,sb,_⟩ := h.unary (record_pr (d+1))
  obtain ⟨ri,rootN,ra,rb,_⟩ := h.unary (Sort.root_pr (d+1))
  obtain ⟨di,digitN,da,db,_⟩ := h.unary (Sort.digit_pr (d+1))
  obtain ⟨ui,ua⟩ := h.pr (Sort.sub_pr (d+1))
  obtain ⟨ci,ca⟩ := h.pr (Sort.child_pr (d+1))
  obtain ⟨mi,ma⟩ := h.names _ (Wide.mark_re d)
  obtain ⟨ti,ta⟩ := h.names _ (Wide.work_re d)
  choose ei ea using fun i => h.pr (Wide.edge_pr d i)
  obtain ⟨ai,ae⟩ := h.names _ (Wide.action_re d)
  let L : Names (d+1) := ⟨wi,mi,ei,ti,ai,si,ri,ci,ui,0⟩
  let I : View L RawModel.standardModel :=
    ⟨(Wide.board d).width,Wide.record (d+1),Sort.root (d+1),wa,sa,ra⟩
  let J : View L R := ⟨widthN,stateN,rootN,wb,sb,rb⟩
  have b := wide_board_eq (d := d) I rfl ma ea ta
  have e : standard L.step = advance d := ae
  have rules : I.board.Rules RawModel.standardModel.M (d+1) (standard L.step) := by
    rw [b,e]
    exact Wide.rules _
  obtain ⟨t,g⟩ := move_all J h I rules (begin I b rfl rfl ca e)
  obtain ⟨A,a,u,c,l,v⟩ := h.tree (Sort.tree (d+1)) standard_less R.less
    (Bare.Free.order_eq (Nat.succ_pos d)) ua ca ra rb da db
  have graph : Fibre.Graph A R.M J.state (W L.step) := by
    constructor
    · rw [l]
      exact fn_of R rb
    · rw [u]
      exact R.relation _
    · rw [c]
      exact R.relation _
    · rw [v]
      exact fn_of R db
    · rw [a]
      exact R.relation _
    · exact fn_of R sb
    · rw [c]
      exact fun {_ _} b => g.2 _ _ b
  rw [← a]
  apply General.induction graph (isInternal J) t p
  rw [l]
  intro n
  have q := g.1 n
  exact ⟨q.1,q.2.1,t.shape _ q.1,q.2.2⟩

#print axioms all
end OneY.PairPTO.Window.Relax.Serial.Wide
