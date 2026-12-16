import JointNext.HeadCode

namespace GapStudy.Joint.Old
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open OmegaY.PTO.Gap Reduct Thin
open OldInduction (old)
open NatPlus (wObj)
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {d : ℕ} {f g : ℕ → ℕ} {σ : ℕ → Old V} {ρ : ℕ → Num V} {η : ℕ → Num V → Prop}

theorem Fits.addN (e : Fits H f g σ ρ η) (s : Space (d+1) f) (t : Space (d+1) g)
    (i : ℕ) (n : Num V) : Fits H (update f i (d+3)) g (update σ (d+3) (old H n)) (update ρ i n) η := by
  refine ⟨by rw [update_of_ne (by omega : 1 ≠ d+3),e.w],?_,?_,?_⟩
  · intro j
    by_cases b : j=i
    · simp [b]
    rw [update_of_ne b,update_of_ne b,update_of_ne (s.skip j),e.num]
  · intro j
    rw [update_of_ne (t.skip j)]
    exact e.real _
  intro j
  rw [update_of_ne (t.skip j),e.eqn]

theorem Fits.addR (e : Fits H f g σ ρ η) (s : Space (d+1) f) (t : Space (d+1) g)
    (i : ℕ) (r : Old V) (a : RealName H r) :
    Fits H f (update g i (d+3)) (update σ (d+3) r) ρ (update η i (readR H r)) := by
  refine ⟨by rw [update_of_ne (by omega : 1 ≠ d+3),e.w],?_,?_,?_⟩
  · intro j
    rw [update_of_ne (s.skip j),e.num]
  · intro j
    by_cases b : j=i
    · rwa [b,update_self,update_self]
    rw [update_of_ne b,update_of_ne (t.skip j)]
    exact e.real _
  intro j
  by_cases b : j=i
  · simp [b]
  rw [update_of_ne b,update_of_ne (t.skip j),e.eqn,update_of_ne b]

theorem truth (p : Formula) (s : Space (depth p) f) (t : Space (depth p) g)
    (e : Fits H f g σ ρ η) (z : ℕ → Old V → Prop) :
    (render f g p).Real (part V) (fun _ => True) σ z ↔
      p.Real (Eliminate.relation H) (sets H) ρ η := by
  induction p generalizing f g σ ρ η with
  | eq i j => rw [render,Real,Real,e.num,e.num];exact (OldInduction.old_inj H).eq_iff
  | mem i j =>
    rw [render,bel,Real,Real,e.num,← e.eqn]
    rfl
  | rel k i j =>
    rw [render,(BareRun.formula k).read,e.w,e.num,e.num]
    rfl
  | neg _ ih => exact not_congr (ih s t e)
  | and _ _ ih jh =>
    rw [depth] at s t
    exact and_congr (ih (s.more (Nat.le_max_left _ _)) (t.more (Nat.le_max_left _ _)) e)
      (jh (s.more (Nat.le_max_right _ _)) (t.more (Nat.le_max_right _ _)) e)
  | ex i p ih =>
    rw [depth] at s t
    rw [render,Real,Real]
    simp (disch:=omega) only [Real,bel,update_self,update_of_ne,e.w]
    constructor
    · rintro ⟨x,h,u⟩
      obtain ⟨n,rfl⟩ := NatPlus.numbers H x h
      exact ⟨n,(ih (s.move _) (t.more (Nat.le_succ _)) (e.addN s t i n)).mp u⟩
    rintro ⟨n,u⟩
    exact ⟨old H n,NatPlus.mem H n,(ih (s.move _) (t.more (Nat.le_succ _)) (e.addN s t i n)).mpr u⟩
  | exSet i p ih =>
    rw [depth] at s t
    rw [render,Real,Real]
    have d (x) : update σ (depth p+3) x 1 = wObj H := by
      rw [update_of_ne (by omega : 1 ≠ depth p+3),e.w]
    constructor
    · rintro ⟨x,a,u⟩
      rw [sub_real H _ _ _ (d _),update_self] at a
      exact ⟨_,⟨x,a,rfl⟩,(ih (s.more (Nat.le_succ _)) (t.move _) (e.addR s t i x a)).mp u⟩
    rintro ⟨_,⟨x,a,rfl⟩,u⟩
    refine ⟨x,?_,(ih (s.more (Nat.le_succ _)) (t.move _) (e.addR s t i x a)).mpr u⟩
    rwa [sub_real H _ _ _ (d _),update_self]

theorem inputs (s : ∀ i, sets H (η i)) (d x : ℕ) (ρ : ℕ → Num V) :
    ∃ f g σ, Space d f ∧ Space d g ∧ σ 1 = wObj H ∧
      ∀ n, Fits H f g (update σ 0 (old H n)) (update ρ x n) η := by
  choose r m v using s
  let f := fun i => if i=x then 0 else d+3+2*i
  let g := fun i => d+3+2*i+1
  let σ := fun i : ℕ =>
    if i=1 then wObj H else
    if (i-(d+3))%2 = 0 then old H (ρ ((i-(d+3))/2)) else r ((i-(d+3))/2)
  refine ⟨f,g,σ,fun i => ?_,fun i => Or.inr (by unfold g;omega),by simp [σ],?_⟩
  · unfold f
    split <;> omega
  intro n
  have d' (i) : update σ 0 (old H n) (g i) = r i := by
    rw [update_of_ne (by unfold g;omega : g i ≠ 0)]
    simp only [σ,g,if_neg (by omega : d+3+2*i+1 ≠ 1),if_neg
      (by omega : (d+3+2*i+1-(d+3))%2 ≠ 0),show (d+3+2*i+1-(d+3))/2=i by omega]
  refine ⟨by simp [σ],?_,fun i => by rw [d'];exact m _,fun i => by rw [d',v]⟩
  intro i
  by_cases h : i=x
  · simp [f,h]
  rw [update_of_ne h]
  simp only [f,if_neg h,update_of_ne (by omega : d+3+2*i ≠ 0),σ,
    if_neg (by omega : d+3+2*i ≠ 1),if_pos (by omega : (d+3+2*i-(d+3))%2=0),
    show (d+3+2*i-(d+3))/2=i by omega]

#print axioms truth
end GapStudy.Joint.Old
