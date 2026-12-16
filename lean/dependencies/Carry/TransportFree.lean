/-
Adapted from BareGap/{Transport,Assemble}.lean in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Transfer the complete threshold board, its tree and its width restriction into arbitrary test models.
-/
import Carry.FreeTests
import Carry.Fibres
import OneYTruth.BareGap.Assemble

namespace OneY.PairPTO.Window.Relax.Serial
open ACA ACA.Geo ACA.Geo.Mixed ACA.Geo.Mixed.Syntax
open ACA.Transfer
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin ACA.Second Calibration
variable {N : Type} [LinearOrder N] [Zero N] {d : ℕ}
  {W : ℕ → N → N → Prop} {P : N → Prop}
theorem free_board_eq {m : ℕ} {L : Names (d+m)} (I : View L RawModel.standardModel)
    (a : I.width = (board d m).width)
    (b : standard L.mark = marked d m)
    (c : ∀ i, standard (L.edge i) = fact (d := d) (m := m) i)
    (e : standard L.work = tasks d) :
    I.board = board d m := by
  unfold View.board
  rw [a,b,e]
  have t : RawModel.standardModel.pair = Nat.pair := rfl
  simp only [t,c,fact,tasks,Nat.unpair_pair]
  rfl

theorem free_enter {m : ℕ} {L : Names (d+m)} (I : View L RawModel.standardModel)
    (p : I.board = board d m)
    (q : I.root = Sort.root (d+1)) (t : I.state = (Sort.machine (d+1)).state)
    (b : standard L.sub = Sort.Sub (d+1))
    (c : standard L.child = Sort.Child (d+1))
    (f : some L.dom = Bare.Free.domainCode (d+1) m)
    (e : standard L.step = Sort.step (d+1)) : Entry I m := by
  unfold Entry
  rw [p,q,t,b,c,e]
  refine ⟨?_,fun _ _ h => (Sort.machine (d+1)).sound h⟩
  intro n x h l
  have dom : Descent.inside standard (Bare.Free.domainCode (d+1) m) x := by rw [← f]; exact l
  rw [Bare.Free.domain_eq] at dom
  have hn : n = m := (Sort.sub_root.mp h).trans dom
  subst n
  change (board d m).mark ((Sort.machine (d+1)).state ((Sort.machine (d+1)).root m)) ∧
    (board d m).width ((Sort.machine (d+1)).state ((Sort.machine (d+1)).root m)) =
      Start.numeral RawModel.full m
  rw [num_eq,(Sort.machine (d+1)).begin_at]
  exact ⟨(init d m).1,(init d m).2.1⟩


noncomputable def actionIndex (s : Nat) : Nat :=
  (standard_names (Sort.step s) (Sort.step_re s)).choose

theorem action_eq (s : Nat) : standard (actionIndex s) = Sort.step s :=
  (standard_names _ (Sort.step_re s)).choose_spec

theorem fixed (h : Transfer standard W P) (R : RawModel W) {m : ℕ}
    {K : Ledger R.M d (d+m+1)} (p : Start K) :
    Descent.OnDomain W (Ad R.M) (Bare.Free.domainCode (d+1) m) (Bare.Free.orderCode (d+1)) := by
  obtain ⟨wi,widthN,wa,wb,_⟩ := h.unary (Serial.width_pr d m)
  obtain ⟨si,stateN,sa,sb,_⟩ := h.unary (Sort.table_pr (d+1))
  obtain ⟨ri,rootN,ra,rb,_⟩ := h.unary (Sort.root_pr (d+1))
  obtain ⟨di,digitN,da,db,_⟩ := h.unary (Sort.digit_pr (d+1))
  obtain ⟨ui,ua⟩ := h.pr (Sort.sub_pr (d+1))
  obtain ⟨ci,ca⟩ := h.pr (Sort.child_pr (d+1))
  obtain ⟨mi,ma⟩ := h.names _ (Serial.mark_re d m)
  obtain ⟨ti,ta⟩ := h.names _ (Serial.work_re d)
  choose ei ea using fun i => h.pr (Serial.edge_pr d m i)
  let L : Names (d+m) := ⟨wi,mi,ei,ti,actionIndex (d+1),si,ri,ci,ui,
    indexOf (Bare.Free.fibreCode (d+1) m)⟩
  let I : View L RawModel.standardModel :=
    ⟨(Serial.board d m).width,(Sort.machine (d+1)).state,Sort.root (d+1),wa,sa,ra⟩
  let J : View L R := ⟨widthN,stateN,rootN,wb,sb,rb⟩
  have b := free_board_eq (d := d) (m := m) I rfl ma ea ta
  have e : standard L.step = Sort.step (d+1) := action_eq _
  have rules : I.board.Rules RawModel.standardModel.M d (standard L.step) := by
    rw [b,e]
    exact Serial.rules _ _
  obtain ⟨t,g⟩ := move J h I rules (free_enter I b rfl rfl ua ca rfl e)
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
  have cut : Ad R.M (Descent.inside W (Bare.Free.domainCode (d+1) m)) :=
    R.relation L.dom R.M.ident R.M.ident
  unfold Descent.OnDomain
  rw [← a]
  apply Fibre.induction graph (isInternal J) t p cut
  rw [u,l]
  intro n x sub dom
  have q := g.1 n x sub dom
  exact ⟨q.1,q.2,t.shape _ q.1⟩

#print axioms fixed
end OneY.PairPTO.Window.Relax.Serial
