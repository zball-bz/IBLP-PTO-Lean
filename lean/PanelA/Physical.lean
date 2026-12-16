import PanelA.Intervals

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable IBLP IBLP.WF030 IBLP.Shift
variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

theorem gate_frame {s k : ℕ} (d : Stem genuine s) (g : Gate genuine k s) :
    (blockAt k).Fits (Ordinary.frame d) :=
  ⟨(real_block g).toSetUp,real_sub g,by
    have m := g.cut;rw [P_std] at m;exact m,fun _ m => real_sends g m⟩

theorem rows_std {s : ℕ} (h : Live genuine s) : Rows (History.diagram (raw genuine s)) := by
  obtain ⟨T,l,e⟩ := reach_std.mp h.2.2
  rw [l,History.diagram_encode];exact (sound030.ofPath e.path).rows

theorem gate_basics (A : World) : ∀ k s, Gate A k s →
    base A k≤P A k ∧ φ A k (P A k)=size A (Q A k)+1 ∧
    (∀ i, i<base A k → φ A k i=i) ∧
    (∀ i j, P A k ≤ i → i<j → φ A k i+len A (pad A k i)<φ A k j) := by
  apply Arith.transfer (P:=fun A => ∀ k s, Gate A k s →
    base A k≤P A k ∧ φ A k (P A k)=size A (Q A k)+1 ∧
    (∀ i, i<base A k → φ A k i=i) ∧
    (∀ i j, P A k ≤ i → i<j → φ A k i+len A (pad A k i)<φ A k j))
  · route_form
  intro k s g
  have z := real_block g
  rw [le_std,base_std,P_std,φ_std,add_std,size_std,Q_std,History.diagram_encode]
  refine ⟨z.ctrl.minimum,z.main_φ,?_,?_⟩
  · intro i t
    rw [lt_std] at t
    rw [φ_std];exact z.old i t
  intro i j a b
  rw [le_std] at a
  rw [lt_std] at b
  rw [lt_std,add_std,len_std,pad_std,read_nums,φ_std,φ_std]
  exact z.disjoint a b


theorem raw_moved {k s t : ℕ} (h : Track genuine k s t) :
    History.diagram (raw genuine t)=(blockAt k).done (History.diagram (raw genuine s)).length := by
  rw [h.raw,done_std,History.diagram_encode,size_std]

theorem physical_points (A : World) : ∀ k s t i j, Reply A s k t → P A k ≤ i →
    i≤size A (raw A s) → j≤len A (pad A k i) →
    p A t (φ A k i+j)=side A k i j ∧ e A t (φ A k i+j)=side A k i (j+1) := by
  apply Arith.transfer (P:=fun A => ∀ k s t i j, Reply A s k t → P A k ≤ i →
    i≤size A (raw A s) → j≤len A (pad A k i) →
    p A t (φ A k i+j)=side A k i j ∧ e A t (φ A k i+j)=side A k i (j+1))
  · route_form
  intro k s t i j h l b a
  rw [le_std,P_std] at l
  rw [le_std] at b
  rw [le_std,len_std,pad_std,read_nums] at a
  have f := real_block h.gate
  have r := f.hits (real_height h.gate) i l b
  have g := f.lookup l a b
  rw [p_std,e_std,add_std,φ_std,add_std,side_std,side_std,raw_moved h.track]
  rw [size_std] at g
  rw [g]
  exact ⟨r.piv _ a,r.cen _ a⟩

theorem physical_origin (A : World) : ∀ k s i, Gate A k s → 0 < i → i≤size A (raw A s) →
    pivot A (row A (X A k) i)=p A s i ∧ center A (row A (X A k) i)=e A s i := by
  apply Arith.transfer (P:=fun A => ∀ k s i, Gate A k s → 0 < i → i≤size A (raw A s) →
    pivot A (row A (X A k) i)=p A s i ∧ center A (row A (X A k) i)=e A s i)
  · route_form
  intro k s i d v a
  rw [lt_std] at v
  rw [le_std,size_std] at a
  have e := lineInitial ((real_sub d).trans (List.dropLast_prefix _)) a v
  have q : row genuine (X genuine k) i=row genuine (raw genuine s) i :=
    (row_std ..).trans ((congrArg encode e).trans (row_std ..).symm)
  rw [q]
  exact ⟨rfl,rfl⟩

theorem physical_pad (A : World) : ∀ k s t i, Reply A s k t → on A s i → P A k ≤ i →
    hot A s i → pad A k i=mid A k s t (e A s i) := by
  apply Arith.transfer (P:=fun A => ∀ k s t i, Reply A s k t → on A s i → P A k ≤ i →
    hot A s i → pad A k i=mid A k s t (e A s i))
  · route_form
  intro k s t i d n l a
  rw [le_std,P_std] at l
  have h := d.src.1.link i n a
  have c := (Ordinary.edge_frame d.src.1.stem ..).mp h.source
  rw [p_std,e_std] at c
  have u := h.eLt
  rw [lt_std,e_std] at u
  have z := gate_frame d.src.1.stem d.gate
  have b := (Ordinary.frame d.src.1.stem).bounded n
  have sub : (blockAt k).front i <+: (Ordinary.frame d.out.1.stem).raw := by
    change _ <+: History.diagram (raw genuine t)
    rw [raw_moved d.track]
    exact z.prior l (Nat.le_succ_of_le b)
  have f := ((real_block d.gate).hits z.length _ l b).along z l b
    (rows_std d.out) sub c u
  rw [mid,between_std,pad_std,φ_std,φ_std,q_std,e_std]
  exact congrArg encode f


#print axioms physical_pad
#print axioms physical_points

end
end GapStudy.ThreeSort.Local.Arith.Moves
