import PanelPlan.Scan

namespace GapStudy.Chart
open IBLP IBLP.Shift IBLP.WF030
noncomputable section
variable {X Y Z : Diagram} {k : Block} {a b c h m n i j u v x y z L : ℕ} {F J : ℕ → ℕ}


open IBLP.Shift.AtBlock

namespace Crossing
variable (d : Crossing k n h m F)
local notation "U" => atRow k.X n
local notation "Q" => k.φ
local notation "T" => atRow (out k) (Q n)
include d

/-! The list of retained marks and the exact cell correspondence.
Every statement is about the literal row returned by op. -/
theorem marks (e : i≤m) : (T i).marks=List.range' (Q n) i := by
  rw [d.row e]
  have p := d.read e
  apply List.Perm.eq_of_pairwise (le:=fun x y : ℕ => x≤y)
    (fun _ _ _ _ a b => Nat.le_antisymm a b) (markSort _ _ _)
    ((List.pairwise_lt_range' 1).imp (fun t => Nat.le_of_lt t))
  apply (List.perm_ext_iff_of_nodup p.marks ((List.pairwise_lt_range' 1).imp
    (fun t => Nat.ne_of_lt t))).mpr
  intro x
  rw [List.mem_range'_1]
  constructor
  · intro r
    obtain ⟨y,b,z,c,_,q,l,h,rfl⟩ := p.marked r
    have a := (p.oldMark (List.mem_of_mem_drop (c.right p.shape.toShape)) q).1
    rw [d.deck.marks _ e,List.mem_range'_1] at a
    rw [d.fill e c,List.length_nil] at h
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a.1
    rw [d.site (by omega : u≤m+1)];omega
  rintro ⟨y,z⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le y
  rw [←d.site (by omega : u≤m+1)]
  exact Block.WellFilled.keep (d.kept e (by omega : u < i)) (Nat.zero_le _)

theorem cells (e : i≤m) : Cell (T i) x y z ↔
    (x=Q (F 0) ∧ y=Q (F 1) ∧ z=Q h) ∨
      ∃ j, j < i ∧ x=Q (F (j+1)) ∧ y=Q (F (j+2)) ∧ z=Q n+j := by
  have p := d.read e
  rw [d.row e]
  have r (a b c) (z0 : Cell (U i) a b c) : Cell (k.full (n+i)) (Q a) (Q b) (Q c) := by
    have s := p.col z0 (Nat.zero_le _)
    rw [d.fill e z0] at s
    exact s
  constructor
  · intro a
    obtain ⟨u,v,w,c,j,l,rfl,rfl,rfl⟩ := p.decode a
    rw [d.fill e c,List.length_nil] at l
    rw [d.fill e c,Nat.eq_zero_of_le_zero l]
    change (Q u=Q (F 0) ∧ Q v=Q (F 1) ∧ Q w=Q h) ∨ _
    rcases (d.deck.cells _ e _ _ _).mp c with ⟨rfl,rfl,rfl⟩|⟨b,z,rfl,rfl,rfl⟩
    · exact .inl ⟨rfl,rfl,rfl⟩
    exact .inr ⟨_,z,rfl,rfl,d.site (by omega)⟩
  rintro (⟨rfl,rfl,rfl⟩|⟨j,l,rfl,rfl,rfl⟩)
  · exact r _ _ _ ((d.deck.cells _ e _ _ _).mpr (.inl ⟨rfl,rfl,rfl⟩))
  rw [←d.site (by omega : j≤m+1)]
  exact r _ _ _ ((d.deck.cells _ e _ _ _).mpr (.inr ⟨j,l,rfl,rfl,rfl⟩))

theorem deck_out : Deck (out k) (Q n) (Q h) m (Q ∘ F) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun _ l => d.marks l,fun _ l _ _ _ => d.cells l⟩
  · intro i l
    rw [d.row l,←d.site (by omega : i≤m+1)];exact (d.read l).complex
  · have p := d.scan (Nat.zero_le _)
    rw [d.row (Nat.zero_le _),(d.run.trivial_row p.lo p.hi d.deck.two.le).2,
      p.map.count,d.deck.two]
  · intro i l;rw [d.row l,(d.read l).first,d.deck.first _ l];rfl
  · intro i l;rw [d.row l,(d.read l).pivot,d.deck.pivot _ l];rfl
  · intro i l;rw [d.row l,(d.read l).center,d.deck.center _ l];rfl
  · intro i l;rw [d.row l,(d.read l).head,d.deck.head _ l]
  intro i l
  have q := d.read l
  rw [d.row l,q.father,d.fill l q.shape.stop,d.deck.parent _ l,d.site (by omega : i≤m+1)]
  rfl

#print axioms deck_out
end Crossing

end
end GapStudy.Chart
