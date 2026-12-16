import GapNext.JEntry

/-! Interpret the verified primitive transcript comparison in an arbitrary model
of the auxiliary arithmetic truths, with a strict-root initial chain.
The argument follows Carry/TransportFree and its upstream dependencies in
Phyrion1343/WO-PTO-Lean b4dc246 (Apache-2.0, see ../LICENSE-WO-PTO-Lean),
with the strict initial charge convention used throughout this development. -/
namespace GapStudy.GapNext.SpineOrder
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Geo OneY.PairPTO.ACA.Geo.Mixed
open GapStudy.GapNext.Spines
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {n m i j : ℕ}
    {K : Ledger M 1 2} {B : Board N 1} {z : N}


open OneY.PairPTO.Window.Relax ACA.Geo.Mixed.Syntax ACA.Transfer
open OmegaY.PTO.Gap
variable {W : ℕ → N → N → Prop} {P : N → Prop} {L : Names 1}

theorem grid_eq (I : View L RawModel.standardModel) (a : I.width=(grid m).width)
    (b : standard L.mark = fact m)
    (c : ∀ i, standard (L.edge i)= Serial.fact (d:=1) (m:=0) i)
    (e : standard L.work = Serial.tasks 1) : I.board=grid m := by
  unfold View.board
  rw [a,b,e]
  have t : RawModel.standardModel.pair=Nat.pair := rfl
  simp only [t,c,Serial.fact,Serial.tasks,Nat.unpair_pair]
  rfl

theorem enters (I : View L RawModel.standardModel) (p : I.board=grid m)
    (q : I.root=Transcript.root m) (t : I.state=(Transcript.machine m).state)
    (c : standard L.child=Transcript.Child m) (u : standard L.step=Serial.Sort.step 2) :
    Entry I m := by
  unfold Entry
  rw [p,q,t,c,u]
  refine ⟨?_,fun _ _ h => (Transcript.machine m).sound h⟩
  intro n
  change StrictInit RawModel.full (grid m) m
    ((Transcript.machine m).state ((Transcript.machine m).root n))
  rw [(Transcript.machine m).begin_at]
  refine ⟨(init m n).1,?_,fun _ _ _ e => (strict_init e).1⟩
  rw [num_eq]
  exact (init m n).2.1

theorem fixed (h : Transfer standard W P) (R : RawModel W)
    {K : Ledger R.M 1 2} (p : Steps K m) : TI R.M (W (relation m)) := by
  obtain ⟨wi,widthN,wa,wb,_⟩ := h.unary (Serial.width_pr 1 0)
  obtain ⟨si,stateN,sa,sb,_⟩ := h.unary (Transcript.table_pr m)
  obtain ⟨ri,rootN,ra,rb,_⟩ := h.unary (Transcript.root_pr m)
  obtain ⟨di,digitN,da,db,_⟩ := h.unary (Transcript.digit_pr m)
  obtain ⟨ui,ua⟩ := h.pr (Transcript.sub_pr m)
  obtain ⟨ci,ca⟩ := h.pr (Transcript.child_pr m)
  obtain ⟨mi,ma⟩ := h.names _ (track_re m)
  obtain ⟨ti,ta⟩ := h.names _ (Serial.work_re 1)
  choose ei ea using fun i => h.pr (Serial.edge_pr 1 0 i)
  let L : Names 1 := ⟨wi,mi,ei,ti,Serial.actionIndex 2,si,ri,ci,ui,0⟩
  let I : View L RawModel.standardModel :=
    ⟨(grid m).width,(Transcript.machine m).state,Transcript.root m,wa,sa,ra⟩
  let J : View L R := ⟨widthN,stateN,rootN,wb,sb,rb⟩
  have b := grid_eq (m:=m) I rfl ma ea ta
  have e : standard L.step = Serial.Sort.step 2 := Serial.action_eq _
  have law : I.board.Rules RawModel.standardModel.M 1 (standard L.step) := by
    rw [b,e]
    exact rules _
  obtain ⟨t,g⟩ := transport J h I law (enters I b rfl rfl ca e)
  obtain ⟨A,a,u,c,l,v⟩ := h.tree (Transcript.tree m) standard_less R.less
    (order_eq m) ua ca ra rb da db
  have graph : Fibre.Graph A R.M J.state (W L.step) := by
    constructor
    · rw [l]; exact fn_of R rb
    · rw [u]; exact R.relation _
    · rw [c]; exact R.relation _
    · rw [v]; exact fn_of R db
    · rw [a]; exact R.relation _
    · exact fn_of R sb
    · rw [c]; exact fun {_ _} k => g.2 _ _ k
  rw [← a]
  apply SpineOrder.induction graph (isInternal J) t p
  rw [l]
  exact g.1

#print axioms fixed
end GapStudy.GapNext.SpineOrder

