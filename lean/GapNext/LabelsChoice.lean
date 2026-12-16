import GapNext.LabelsNames

/-! At one new name all demands agree. They either specify a numeral or require a witness for a single external formula at a single finite assignment. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N U : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {V : ℕ → U → U → Prop} {Y : N → U} {σ τ : ℕ → N}
  {e r x y z t a b m n : N} {i j k l : ℕ} {p q : Formula} {C : Schema}


def Picks (V : ℕ → U → U → Prop) (σ : ℕ → U) (y : U) : Formula → Prop
  | .ex i f => Test.At V (.ex i f) σ → Test.At V f (update σ i y)
  | _ => True

def Need (C : Schema) (R : Raw W) (V : ℕ → U → U → Prop)
    (D Y : N → U) (n : N) (v : U) :=
  (∀ i, numer R i=n → D i=v) ∧ ∀ p∈C.nodes, ∀ x,
    C.fresh R p (coord R x)=n → Picks V (Y ∘ coord R x) v p

theorem use_slots (V : ℕ → U → U → Prop) {ρ η : ℕ → U} (f : p∈C.nodes)
    (h : ∀ i<C.arity, ρ i=η i) : Test.At V p ρ ↔ Test.At V p η :=
  (Ren.identity p).transfer (fun _ t => h _ (C.free_lt f t)) (fun _ _ => rfl)

theorem picks_slots {ρ η : ℕ → U} (h : p∈C.nodes)
    (e : ∀ i<C.arity, ρ i=η i) (v : U) : Picks V ρ v p ↔ Picks V η v p := by
  cases p with
  | ex i f =>
    refine imp_congr (use_slots V h e) (use_slots V (C:=C) (C.closed _ h).2 ?_)
    intro j g
    by_cases d : j=i
    · subst j;rw [update_self,update_self]
    rw [update_of_ne d,update_of_ne d,e j g]
  | _ => rfl

theorem choice (A : Arithmetic R) (C : Schema) (V : ℕ → U → U → Prop)
    (D Y : N → U) (n : N) : ∃ v, Need C R V D Y n v := by
  by_cases t : ∃ x, numer R x=n
  · obtain ⟨x,rfl⟩ := t
    exact ⟨D x,fun _ e => congrArg D (A.numer_inj e),
      fun _ _ _ e => (A.distinct e.symm).elim⟩
  have z (v : U) : ∀ x, numer R x=n → D x=v := fun x g => (t ⟨x,g⟩).elim
  by_cases s : ∃ p∈C.nodes, ∃ x, C.fresh R p (coord R x)=n
  · obtain ⟨p,h,x,rfl⟩ := s
    have w : ∃ v, Picks V (Y ∘ coord R x) v p := by
      cases p with
      | ex i f =>
        by_cases q : Test.At V (.ex i f) (Y ∘ coord R x)
        · obtain ⟨v,v'⟩ := q
          exact ⟨v,fun _ => v'⟩
        exact ⟨D x,fun a => (q a).elim⟩
      | _ => exact ⟨D x,trivial⟩
    obtain ⟨v,w⟩ := w
    refine ⟨v,z v,?_⟩
    intro q l y k
    obtain ⟨rfl,f⟩ := A.witness_unique h l k.symm
    exact (picks_slots h (fun i m => congrArg Y (f i m)) v).mp w
  exact ⟨D n,z _,fun p h x e => (s ⟨p,h,x,e⟩).elim⟩

theorem need_agree (A : Arithmetic R) {D Y Z : N → U} {v : U}
    (w : Need C R V D Y n v) (h : ∀ i, W lessIndex i n → Y i=Z i) : Need C R V D Z n v := by
  refine ⟨w.1,?_⟩
  intro p e x l
  exact (picks_slots e (fun i m => h _ (l ▸ (A.earlier C p (coord R x) m))) v).mp (w.2 p e x l)

#print axioms choice
end GapStudy.GapNext.Ceiling.Checker
