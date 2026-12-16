import GapBridge.RowsSlots

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneGrid.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParameterRows
open Function Reduct RowRec BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadBackground (base)
variable {k : ℕ} {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {N n : Num V} {o : U} {Γ : Set (X → U)} {s t : Idx H k} {i j : U}
  {l u v : Num V} {x y : Axis H}
noncomputable section

theorem schedule (D : PacketTower.Data H (k+1) (GOne.stop H l n)) (mo : Mem V o D.d)
    (past : ∀ u s x i, number H l ≤ number H u → EntryAt D u s x i → Mem V o i) :
    Nonempty (Schedule D n o) := by
  classical
  let Chart := fun s i => (Good n s ∧ Found D l s i) ∨ (¬Good n s ∧ o = i)
  have unique (s) : ∃! i, Chart s i := by
    by_cases gs : Good n s
    · obtain ⟨u,x,w⟩ := GOne.place_exists l (front_good gs)
      obtain ⟨i,e,t⟩ := unique_at D s x (w.bounds (front_good gs)).2
      refine ⟨i,.inl ⟨gs,u,x,w,e⟩,?_⟩
      intro j r
      obtain ⟨_,v,y,q,p⟩ := r.resolve_right (fun h => h.1 gs)
      obtain ⟨rfl,rfl⟩ := w.unique q
      exact t _ p
    exact ⟨o,.inr ⟨gs,rfl⟩,fun _ h =>
      (h.resolve_left (fun e => gs e.1)).2.symm⟩
  let f := fun s => (unique s).choose
  have at_ (s) : Chart s (f s) := (unique s).choose_spec.1
  have here (s) (h : Good n s) : Found D l s (f s) :=
    ((at_ s).resolve_right (fun a => a.1 h)).2
  refine ⟨⟨f,?_,?_,?_,?_,?_⟩⟩
  · intro s
    rcases at_ s with ⟨_,u,x,_,h⟩|⟨_,h⟩
    · exact (D.grid.2.2.2.2.2.1 _).mpr ⟨_,h⟩
    exact h ▸ mo
  · intro s t gs gt st
    obtain ⟨u,x,p,q⟩ := here _ gs
    obtain ⟨v,y,r,d⟩ := here _ gt
    exact entry_lt D q d (place_lt p r st)
  · intro s gs
    obtain ⟨u,x,p,q⟩ := here _ gs
    exact past _ _ _ _ (p.bounds (front_good gs)).1 q
  · intro s gs
    obtain ⟨u,x,p,q⟩ := here _ gs
    obtain ⟨i,e,_⟩ := D.grid.2.2.2.2.1 (addressD (GOne.stop H l n) s x)
      ⟨_,_,(base H).pair_spec _ _,.inr rfl,word_ok s x⟩
    exact ⟨i,(D.grid.2.2.2.2.2.1 _).mpr ⟨_,e⟩,
      entry_lt D (v := GOne.stop H l n) (y := x) (t := s) q e (.inl (p.bounds (front_good gs)).2)⟩
  · intro X Γ s i p q
    have h := good_small n p
    apply ((h.and (found_small D l p q)).or (h.neg.and (Def.eq (Term.const o) q))).congr
    intro x
    exact ⟨fun e => ((unique _).choose_spec.2 _ e).symm,fun e => e ▸ at_ _⟩

theorem tail (M : Universe Truth.checks (k+1) true V) (P : Finset U) (n : Num V) :
    ∃ (N : Num V) (D : PacketTower.Data M.toHeadData (k+1) N) (o : U),
      Mem V o D.d ∧ (∀ x ∈ P, Mem V x (D.L (D.start o))) ∧ Nonempty (Schedule D n o) := by
  let H := M.toHeadData
  obtain ⟨s,r⟩ := PacketTower.packet_set H P
  obtain ⟨J,E,b,⟨pw,x,y,m,l,hx,hy,p,q,t⟩,h⟩ := PacketTower.covered M s
  have hm := PacketTower.finite_op H p (PacketTower.numeral H hx) ((H.numbers _).mp J.property)
  have hl := PacketTower.finite_op H q hm (PacketTower.numeral H hy)
  let j : Num V := ⟨l,(H.numbers _).mpr hl⟩
  let w := HeadClock.bump H j
  have jw : number H j < number H w := HeadClock.bump_gt H j
  let N := GOne.stop H w n
  have jN : number H j < number H N :=
    jw.trans ((GOne.after H w n).trans (show number H (HeadClock.offset H (HeadClock.bump H w) n) <
      number H N from HeadClock.bump_gt H (HeadClock.offset H (HeadClock.bump H w) n)))
  obtain ⟨D,d⟩ := PacketTower.all M N
  obtain ⟨i,mi,c,u⟩ := PacketTower.before_tail D pw t jN
  have inc := D.include_last E mi (fun z mz => d i mi _ (c z mz))
  refine ⟨N,D,i,mi,r _ (D.trans _ (.inl (D.stage _ mi).2)) (inc _ h),?_⟩
  exact schedule (l := w) D mi fun v s z _ le e =>
    u v.val (jw.trans_le le) _ _ _ (word_ok s z) ((base H).pair_spec _ _) e

end
#print axioms schedule
#print axioms tail
end OmegaY.PTO.Gap.Thin.ParameterRows
