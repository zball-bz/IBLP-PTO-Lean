import PanelCut.Read

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Only the terminal mark is replaced. Its earlier entries are
copied exactly. A finite projection keeps all raw rows. -/
variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}
variable {o h : A.N}

theorem Edited.common (e : Edited A s i n o h r t) (a : on A s i) : Common A s t i := by
  refine ⟨fun _ _ _ => by rw [e.rows],?_,e.early⟩
  intro j l
  rcases l.eq_or_lt with rfl|l
  · exact iff_of_true a e.endAt.marked
  exact (e.early _ l).on

theorem Edited.prune (g : Edited A s i n o h r t) (a : on A s i)
    (d : Change A s t i) (q : hot A t i → hot A s i ∧ closed A s (rho A t i) i) :
    Prune A s t := by
  refine ⟨g.rows,by rw [g.tip];exact g.common a,by rw [g.tip];exact a,?_,?_⟩
  · intro j n
    rw [g.tip]
    exact le_of_not_gt fun t => g.more _ t n
  rw [g.tip]
  exact ⟨d,q⟩

theorem endpoint_flag (a : Endpoint A t j (slot A s i) (flag A s i) h r) :
    slot A t j=slot A s i ∧ (start A t j ↔ start A s i) :=
  ⟨a.slot,a.start⟩

abbrev erase (A : World) (s i : A.N) := trim A s i (slot A s i) (flag A s i) 0 0
abbrev lower (A : World) (s i z : A.N) := trim A s i (slot A s i) (flag A s i) 1 z
abbrev raise (A : World) (s i o : A.N) := trim A s i 0 o 0 0
theorem erase_def {Γ : Context} {s i : Value Γ} (h0 : Term Γ s) (h1 : Term Γ i) :
    Term Γ (fun A w => erase A (s A w) (i A w)) := by
  unfold erase
  route_form

theorem lower_def {Γ : Context} {s i z : Value Γ} (h0 : Term Γ s) (h1 : Term Γ i) (h2 : Term Γ z) :
    Term Γ (fun A w => lower A (s A w) (i A w) (z A w)) := by
  unfold lower
  route_form

theorem raise_def {Γ : Context} {s i o : Value Γ} (h0 : Term Γ s) (h1 : Term Γ i) (h2 : Term Γ o) :
    Term Γ (fun A w => raise A (s A w) (i A w) (o A w)) := by
  unfold raise
  route_form


theorem erase_prune (a : Stem A s) (b : on A s i) : Prune A s (erase A s i) := by
  have g := trim_correct a b (slot A s i) (flag A s i) 0 0
  exact g.prune b (.inl (endpoint_flag g.endAt)) (fun d => (g.endAt.hot.mp d rfl).elim)

theorem lower_prune (a : Stem A s) (b : on A s i) (z : hot A s i) (p : closed A s y i) :
    Prune A s (lower A s i y) := by
  have g := trim_correct a b (slot A s i) (flag A s i) 1 y
  apply g.prune b (.inl (endpoint_flag g.endAt))
  intro d
  rw [g.endAt.rho (g.endAt.hot.mp d)]
  exact ⟨z,p⟩

theorem raise_prune (a : Stem A s) (b : on A s i) (d : slot A s i≠0 ∨ o≠0) :
    Prune A s (raise A s i o) := by
  have g := trim_correct a b 0 o 0 0
  have k : ¬hot A (raise A s i o) i := fun v => g.endAt.hot.mp v rfl
  refine g.prune b (.inr ?_) fun e => (k e).elim
  by_cases t : slot A s i=0
  · exact .inr ⟨t,g.endAt.slot,g.endAt.start.mpr (d.resolve_left (not_not_intro t)),k⟩
  exact .inl ⟨t,g.endAt.slot,k⟩

#print axioms erase_prune
#print axioms lower_prune
#print axioms raise_prune

end
end GapStudy.ThreeSort.Local.Arith.Moves
