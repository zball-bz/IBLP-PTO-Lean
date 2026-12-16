import Tiers.Locator

/-! Only locations capable of satisfying the row clause are scheduled.
A totalized graph is used solely to keep the bounded syntax simple. -/
namespace OmegaY.PTO.Gap.Thin.RowRec.Stacked
open Function Reduct BoundedDef RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open GapStudy.Window Bare.Reglue
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {k r : ℕ} {c x : U} {Γ : Set (X → U)}
noncomputable section

structure Schedule (G : Book H c) (k r : ℕ) where
  tick : Request H k r → U
  below : ∀ s, Mem V (tick s) c
  above : ∀ s, Live s → Mem V H.height (tick s)
  lim : ∀ s, Live s → Bare.Endpoint.Limit V (tick s)
  strict : ∀ {s t}, Live s → Live t → s < t → Mem V (tick s) (tick t)
  room : ∀ s, Live s → ∃ j, Mem V j c ∧ Mem V (tick s) j ∧ Bare.Endpoint.Limit V j
  small : ∀ {X : Type} {Γ : Set (X → U)} {s : X → Request H k r} {i : X → U},
      Var H Γ s → Term Γ i → Def V Γ (fun x => tick (s x) = i x)

theorem usable (s : Supply H (k+1)) (P : Finset U) (r : ℕ) :
    ∃ c, ∃ G : Book H c, ∃ L : Schedule G k r,
      ∀ t, Live t → ∀ z, z ∈ P → Mem V z (G.L (L.tick t)) := by
  classical
  obtain ⟨x,u⟩ := PacketTower.packet_set H P
  obtain ⟨c,G,⟨S⟩⟩ := multi s x (r+2)
  obtain ⟨z,h⟩ := PacketTower.word_exists H (k+1)
  obtain ⟨j,_,_,mj,hj,_⟩ := (S.piece 0 (by omega)).1 z h
  have ma : Mem V H.height c := G.F.run.1.1 _ mj _ hj
  let Graph := fun t i => (Live t ∧ Located S t i) ∨ (¬Live t ∧ H.height=i)
  have unique (t) : ∃! i, Graph t i := by
    by_cases a : Live t
    · obtain ⟨i,b,l⟩ := find S a
      exact ⟨i,.inl ⟨a,b⟩,fun y p => l y (p.resolve_right fun h => h.1 a).2⟩
    exact ⟨_,.inr ⟨a,rfl⟩,fun y p => (p.resolve_left fun h => a h.1).2.symm⟩
  let f := fun t => (unique t).choose
  have at_ (t) : Graph t (f t) := (unique t).choose_spec.1
  have loc (t) (a : Live t) : Located S t (f t) := ((at_ t).resolve_right fun h => h.1 a).2
  refine ⟨c,G,⟨f,?_,fun t a => (loc t a).stamp.2.1,fun t a => (loc t a).stamp.2.2.1,
    fun a b e => (loc _ a).lt (loc _ b) e,fun t a => (loc t a).later,?_⟩,?_⟩
  · intro t
    rcases at_ t with ⟨_,e⟩ | ⟨_,a⟩
    · exact e.stamp.1
    rw [←a]
    exact ma
  · intro X Γ t i h e
    have b := live_small h
    apply ((b.and (small_located S h e)).or (b.neg.and (Def.eq (Term.const H.height) e))).congr
    intro y
    exact ⟨fun a => ((unique _).choose_spec.2 _ a).symm,fun a => a ▸ at_ _⟩
  intro t a
  obtain ⟨m,_,_,y,v,w,r,b⟩ := (loc _ a).stamp
  obtain rfl := G.F.unique r
  exact u _ (G.F.trans H _ (.inl m)) b

end
#print axioms usable
end OmegaY.PTO.Gap.Thin.RowRec.Stacked
