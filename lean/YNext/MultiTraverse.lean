import YNext.MultiCold

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)


section
variable {x y : B.N}

namespace ChainMarks
local notation "L" => laterRow B.A (sheet s) x
variable (b : ChainMarks δ m s x i d) (p : Flight B.A (sheet s) x k)
include b p

theorem inside (t : listed s j) : listed d j := by
  rw [listed,b.sheet_eq]
  exact (chain_existing p.live t _ i).on.mp t

theorem next (a : Lawful m d) (h : i≤k) (z : Joins δ m d (L i) f) :
    ChainMarks δ m s x (i+1) f := by
  have w := p.live.2.2.canonical
  have q : nxt B.A (sheet d)=nxt B.A (sheet s)+i := by rw [b.sheet_eq,chain_at w]
  refine ⟨by rw [z.1,b.sheet_eq,chain_step w],?_,?_⟩
  · intro j t
    exact (z.2.keep _ (b.inside p t)).trans (b.carry _ t)
  intro j e
  rcases (lt_succ.mp e).eq_or_lt with rfl|l
  · rw [←q]
    exact ⟨z.2.step.last.right,z.2.placed.trans (congrArg (rise δ).shiftTime
      (b.carry _ (p.edges _ h).left))⟩
  obtain ⟨c,e⟩ := b.fresh _ l
  exact ⟨z.2.step.inOld a.stem c,(z.2.keep _ c).trans e⟩

theorem later (a : Lawful m d) (h : i<k) (v : Aligned δ m d (L i))
    (z : Joins δ m d (L i) f) : Aligned δ m f (L (i+1)) := by
  have c := b.next p a h.le z
  apply v.next a z.2
  · rw [b.sheet_eq,chain_at p.live.2.2.canonical];exact p.step _ h
  rw [c.sheet_eq];exact (p.stage (succ_le.mpr h)).2

theorem cap (h : i<k) (v : Aligned δ m d (L i)) : Cap δ m d (L i) :=
  ⟨v,by rw [b.sheet_eq];exact (p.step_live h).cont⟩

end ChainMarks

theorem traverse (a : Clear T R s) (z : Game T R) (p : Flight B.A (sheet s) x k)
    (v : Aligned δ m s (laterRow B.A (sheet s) x 0))
    (step : ∀ i, i<k → ∀ d, ChainMarks δ m s x i d → Clear T R d →
      Cap δ m d (laterRow B.A (sheet s) x i) →
      ∃ f, Joins δ m d (laterRow B.A (sheet s) x i) f ∧ Clear T R f) :
    ∃ f, ChainMarks δ m s x k f ∧ Clear T R f ∧ Aligned δ m f (laterRow B.A (sheet s) x k) := by
  let P := fun i => ∃ d, ChainMarks δ m s x i d ∧ Clear T R d ∧
    Aligned δ m d (laterRow B.A (sheet s) x i)
  have t : Numeric (fun i => i≤k → P i) := by
    apply z.numeric
    intro Y Γ u h e
    unfold P
    vector_game
  have y : ∀ i, i≤k → P i := by
    apply Case.walk _ t
    · exact fun _ => ⟨s,chain_zero_marks ..,a,v⟩
    intro i ih
    rw [←add_one]
    intro e
    have l := succ_le.mp e
    obtain ⟨d,b,c,g⟩ := ih l.le
    obtain ⟨f,h,u⟩ := step _ l _ b c (b.cap p l g)
    exact ⟨f,b.next p c.1 l.le h,u,b.later p c.1 l g h⟩
  exact y k le_rfl

#print axioms traverse
end
def Warm (T : Case.Table B) (R : Table B (m+1)) (δ : Hull.Gate B)
    (U : Moment B (m+1)) (d : B.O) :=
  ∃ s r, Clear T R s ∧ Cap δ m s r ∧ Joins δ m s r d ∧
    slot B.A (sheet s) (center B.A r)=0 ∧ placeAt δ m s (center B.A r)=U

theorem Warm.internal (z₀ : Game T R) (δ : Hull.Gate B) (U : Moment B (m+1)) :
    Internal (Warm T R δ U) := by
  apply z₀.internal
  intro Y Γ u p h
  unfold Warm
  vector_game

theorem Warm.good (z₀ : Game T R) (l₀ : Locked T R δ) (v : Warm T R δ U d) :
    Good T d := by
  obtain ⟨_,_,a,b,h,_,_⟩ := v
  exact h.good b.1 a z₀ l₀

theorem Cap.earlier (a : Clear T R s) (z₀ : Game T R) (l₀ : Locked T R δ)
    (ih : ∀ V, V<U → Heating T R δ V) (v : Cap δ m s r)
    (p : placeAt δ m s (center B.A r)<U) :
    ∃ d, Joins δ m s r d ∧ Clear T R d := by
  obtain ⟨d,b⟩ := v.install a.1
  refine ⟨d,b,?_⟩
  by_cases h : slot B.A (sheet s) (center B.A r)=0
  · exact ih _ p s r d a v b h rfl
  exact v.cold a z₀ l₀ h b

structure Native (T : Case.Table B) (R : Table B (m+1)) (δ : Hull.Gate B)
    (s : B.O) (r k : B.N) (g f : B.O) : Prop where
  lawful : Lawful m s
  cap : Cap δ m s r
  got : Got T R s k g f
  grown : Growth B.A (sheet s) r k (sheet f)

#print axioms Cap.earlier
end
end YNext.Inside.Language.Multi
