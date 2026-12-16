import PanelPlan.Fresh

namespace GapStudy.Chart
open IBLP IBLP.Shift Encodable ThreeSort.Local Arith Arith.Moves
noncomputable section
variable {X Y Z : Diagram} {k : IBLP.WF030.Block} {a b c h m n i j u v x y z L s t r : ℕ} {F J : ℕ → ℕ}
local notation "A" => genuine


namespace Built
variable (r0 : Built j X F L)
include r0

theorem rename (e : ∀ i, i≤L → F i=J i) : Built j X J L := by
  obtain ⟨a,s,h,t,v⟩ := r0.found
  exact ⟨a,s,(e _ (Nat.zero_le _)) ▸ h,t,v.relabel e⟩

theorem edges (l : i<L) (d : X <+: Y) : Qedge Y (F i) (F (i+1)) := by
  obtain ⟨_,_,h,rfl,p⟩ := r0.found
  exact (p.physical l h.anchor.live.1.stem).lift d

theorem part (w : proper Y) (sub : X <+: Y) (len : Y.length=X.length+(m+1))
    (d : Deck Y (X.length+1) (F L) m F) :
    ∃ s h, Build A (j+1) h (F 0) s ∧ table s=X ∧ Rail s F L ∧ Part s Y m F := by
  obtain ⟨a,s,b,rfl,p⟩ := r0.found
  exact ⟨s,a,b,rfl,p,b.anchor.live,w,sub,by rw [len,lengthAt];omega,
    by rw [p.top];exact d⟩

omit r0 in
theorem close (r0 : Built j X F (m+2)) (cost : m≤j)
    (w : proper Y) (sub : X <+: Y) (len : Y.length=X.length+(m+1))
    (d : Deck Y (X.length+1) (F (m+2)) m F) (next : X.length+1=F (m+3)) :
    Built j Y F (m+3) := by
  obtain ⟨s,h,b,r,p,f⟩ := r0.part w sub len d
  have a := b.anchor
  have k := f.stair p
  have e : BSeat A s (F 0) (F 1) (number A m) (encode Y) :=
    by rw [number_std];exact ⟨k,a.live,a.cold,a.zero,a.closed,a.blue⟩
  have v := b.seal m (Nat.succ_le_succ cost) e
  refine ⟨_,_,v,?_,p.push a.live (k.tack a.live.1.stem) ?_ ?_⟩
  · unfold table;erw [k.written.rows,History.diagram_encode]
  · erw [lengthAt,r,next]
  erw [k.written.slot,p.top,p.price _ le_rfl]
  exact add_std (m+2 : ℕ) 1

omit r0 in
theorem opening (r0 : Built j X F (m+3)) (cost : m≤j)
    (w : proper Y) (sub : X <+: Y) (len : Y.length=X.length+(m+1))
    (d : Deck Y (X.length+1) (F (m+3)) m F) :
    Built j Y (opposite (F (m+3)) (X.length+1)) (m+1) := by
  obtain ⟨s,_,b,r,p,f⟩ := r0.part w sub len d
  have z : Partial s Y m F := ⟨f,p,b.anchor⟩
  have a := z.built b cost
  rwa [p.top,lengthAt,r] at a

#print axioms close
#print axioms opening
end Built

end
end GapStudy.Chart
