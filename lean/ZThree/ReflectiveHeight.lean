import ZThree.Saturation

/-! Any finite family of supported closure requirements can be
imposed at a high position. Countable sets of earlier values give
the sequence closure. The new stage can be taken above all the
elements of an arbitrary previously given set.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K B : Space D} {r : ℕ} {a t μ : Obj D} {P : Obj D → Prop}

theorem initial_segment (u : W.has t) (v : Predecessors t) (d : NoLast t)
    (m : mem (ordinal K) t) :
    ∃ S, W.has (ordinal S) ∧ K < S ∧ Limit S ∧ level S=t := by
  obtain ⟨z,l,e⟩ := ((Mark.id W).ordinal).sep u
  have p : Ordinal z := by
    constructor
    · intro x h y k
      obtain ⟨b,o⟩ := (e _).mp h
      exact (e _).mpr ⟨v _ b _ (earlier k),member_ord o k⟩
    exact fun _ h => ((e _).mp h).2.1
  obtain ⟨S,rfl⟩ := all_ordinals p
  have k := (e _).mpr ⟨m,ordinal_ord K⟩
  have l' : Limit S := by
    refine space_limit ⟨_,k⟩ ?_
    intro x u
    obtain ⟨a,o⟩ := (e _).mp u
    obtain ⟨y,t,h,c⟩ := d x a
    exact ⟨_,(e _).mpr ⟨t,h⟩,(ord_before o h).mp c⟩
  refine ⟨S,l,ordinal_lt.mp k,l',?_⟩
  refine extensional fun x => ?_
  rw [level_order]
  constructor
  · intro f
    obtain ⟨T,g,h⟩ := earlier_stage l' ((before_ordinal _ _).mp f)
    have q := ((e _).mp (ordinal_lt.mpr g)).1
    exact v _ q _ ((before_ordinal _ _).mpr h)
  intro u
  obtain ⟨y,f,k,g⟩ := d x u
  exact trans g (earlier ((e _).mpr ⟨f,k⟩))

theorem Rich.sealed (w : Working W (r+1) (ordinal K)) (p : Rich W K t) :
    Sealed W t := by
  have s := ((mem_ordinal _ _).mp w.omega_lt).1
  intro g h m
  refine p.count _ h (m.cover w.numbers.omega h) ?_
  intro z l
  obtain ⟨i,a,y,k,rfl⟩ := m.1 _ l
  exact p.pair _ _ (p.small _ ((mem_level _ _).mpr (s.down a))) k

theorem Require.high (w : Prepared W (r+1) K) (d : Require W K (r+1) P) (u : W.has a) :
    ∃ S, W.has (ordinal S) ∧ High W K (ordinal S) ∧ Sub a (level S) ∧ P (level S) := by
  have v := w.toWorking
  have k := d.and v ((predecessor_requirement w).and v (no_last_requirement w))
  obtain ⟨t,h,m,q,r,s⟩ := k.realize w (Scope.adj u w.first.1)
  obtain ⟨S,l,b,n,e⟩ := initial_segment h.has r s (m _ ((mem_adj _ _ _).mpr (.inr rfl)))
  exact ⟨S,l,(high_iff l).mpr ⟨n,b,e.symm ▸ h.sealed v⟩,
    e.symm ▸ (show Sub a t from fun _ z => m _ ((mem_adj _ _ _).mpr (.inl z))),e.symm ▸ q⟩

theorem Require.higher (w : Prepared W (r+1) K) (d : Require W K (r+1) P) (u : W.has a) :
    ∃ S, W.has (ordinal S) ∧ High W K (ordinal S) ∧ Inside S a ∧ P (level S) := by
  obtain ⟨S,h,k,m,q⟩ := d.high w (Scope.dbl u u)
  exact ⟨_,h,k,(mem_level _ _).mp (m _ ((mem_dbl _ _ _).mpr (.inl rfl))),q⟩

#print axioms Require.high
#print axioms Require.higher
end GapStudy.ThreeSort.Local.Obj
