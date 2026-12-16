import PanelCut.Write

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}
variable {o h : A.N}

theorem left_nil (A : World) : A.raw.left 0=0 := by
  apply Arith.transfer (P:=fun A => A.raw.left 0=0)
  · route_form
  rfl
theorem fork_raw (A : World) (s i z : A.N) : raw A (fork A s i z)=raw A s :=
  A.raw.left_pair ..
theorem fork_tip (A : World) (s i z : A.N) : tip A (fork A s i z)=i := by
  rw [tip,fork,A.raw.right_pair,A.raw.left_pair]
theorem fork_item (A : World) (s i z j : A.N) :
    item A (fork A s i z) j=nth A (patch A (table A s) i z) j := by
  rw [item,table,fork,A.raw.right_pair,A.raw.right_pair]

theorem same_entry (a : item A s i=item A t i) : Identical A s t i := by
  rw [Identical_iff]
  unfold on slot start hot rho flags node
  rw [a]
  simp

theorem fork_below (l : j < i) (s z : A.N) : Identical A s (fork A s i z) j :=
  same_entry (by rw [fork_item,(patch_read A _ _ _ _).2.1 l])

theorem fork_more (l : i<j) (s z : A.N) : ¬on A (fork A s i z) j := by
  rw [on,fork_item,(patch_read A _ _ _ _).2.2 l,left_nil]
  exact not_not_intro rfl

theorem fork_here (A : World) (s i z : A.N) : item A (fork A s i z) i=z := by
  rw [fork_item,(patch_read A _ _ _ _).1 rfl]

structure Endpoint (A : World) (t i n o h r : A.N) : Prop where
  marked : on A t i
  slot : slot A t i=n
  start : start A t i ↔ o≠0
  hot : hot A t i ↔ h≠0
  rho : h≠0 → rho A t i=r

theorem Endpoint.keep (v : Endpoint A t i n o h r) (a : Identical A t u i) : Endpoint A u i n o h r :=
  ⟨a.on.mp v.marked,(a.slot v.marked).symm.trans v.slot,
    (a.start v.marked).symm.trans v.start,(a.hot v.marked).symm.trans v.hot,
    fun t => (a.rho v.marked (v.hot.mpr t)).symm.trans (v.rho t)⟩

theorem fork_slot (A : World) (s i n o h r : A.N) :
    Endpoint A (fork A s i (entry A n o h r)) i n o h r := by
  constructor <;> simp only [on,slot,start,hot,rho,flags,node,fork_here,entry,
    A.raw.left_pair,A.raw.right_pair,iff_self,implies_true]
  exact (pos_one A).ne'

structure Edited (A : World) (s i n o h r t : A.N) : Prop where
  canon : Normalize A t
  rows : raw A t=raw A s
  tip : tip A t=i
  early : ∀ j, j < i → Identical A s t j
  more : ∀ j, i<j → ¬on A t j
  endAt : Endpoint A t i n o h r

theorem trim_correct (a : Stem A s) (b : on A s i) (n o h r : A.N) :
    Edited A s i n o h r (trim A s i n o h r) := by
  let z := entry A n o h r
  have v : ∀ j, on A (fork A s i z) j → j≤size A (raw A (fork A s i z)) := by
    intro j e
    rw [fork_raw]
    exact (le_of_not_gt (fun l => fork_more l s z e)).trans (a.bounded _ b)
  have g := same_normal A (fork A s i z) v
  exact ⟨g.clean_eq.symm,g.raw.symm.trans (fork_raw ..),g.tip.symm.trans (fork_tip ..),
    fun _ l => (fork_below l s z).trans (g.item _),fun _ l => mt (g.item _).on.mpr (fork_more l s z),
    (fork_slot ..).keep (g.item _)⟩

#print axioms trim_correct

end
end GapStudy.ThreeSort.Local.Arith.Moves
