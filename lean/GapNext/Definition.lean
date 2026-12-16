import GapNext.Selection

/-! A bounded test for the full extension of any internal formula.
The ordinary syntax test can be relativized to the head. No such
relativization is made for the valuation or its entries. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K P R T W : U}


variable {l' d' t' f' v' y' x' i' : X → U}

theorem syntax_small (H : HeadData V) (l : Term Γ f') (e : Term Γ i') :
    Def V Γ (fun x => Parse.Well V (f' x) (i' x)) := by
  have d : Def V Γ (fun x => ∃ a b : Old V,
      a.val=f' x ∧ b.val=i' x ∧ Parse.Well (part V) a b) := by
    refine HullTriangle.exOld H ?_
    intro Y Δ π p a t
    refine HullTriangle.exOld H ?_
    intro Z Θ ρ r b u
    let σ := fun j : ℕ => if j=0 then a ∘ ρ else b
    have valid (j) : Term Θ (fun z => (σ j z).val) := by
      unfold σ
      split_ifs
      · exact r.term t
      exact u
    let m := p.trans r
    exact (Def.eq (r.term t) (m.term l)).and ((Def.eq u (m.term e)).and
      ((Def.head H (Parse.well_matrix 0 1) σ valid).congr fun _ => Parse.well_real 0 1))
  apply d.congr
  intro x
  constructor
  · rintro ⟨a,b,h,k,w⟩
    rw [←h,←k]
    exact (Parse.head_well H _ _).mp w
  exact Parse.well_old H

def FormulaFor (H : HeadData V) (P f v : U) :=
  ∃ n, Mem V n H.omega ∧ ∃ m, Mem V m H.omega ∧ Val.Bounded.GraphOn V P v n ∧
    Levels.Before V n m ∧ Parse.Well V f m

theorem formula_small (H : HeadData V) (P : U) (l : Term Γ f') (r : Term Γ v') :
    Def V Γ (fun x => FormulaFor H P (f' x) (v' x)) := by
  refine some_in (.const H.omega) ?_
  intro Y Δ π t n a
  refine some_in (.const H.omega) ?_
  intro Z Θ ρ e m b
  let s := t.trans e
  exact (graph_small (.const P) (s.term r) (e.term a)).and
    ((step_small (e.term a) b).and (syntax_small H (s.term l) b))

theorem legal_iff (H : HeadData V) (row : Truth.RowTest V a d t)
    (sub : PacketTower.Below V a P) :
    Levels.Legal V (Truth.tests V) a d f v ↔ Mem V v d ∧ FormulaFor H P f v := by
  constructor
  · rintro ⟨l,n,m,len,s,w⟩
    obtain ⟨k,p,g,r⟩ := (row.1.1 _).mp l
    obtain rfl := Val.same_length H len g
    obtain ⟨j,z,e⟩ := H.least.1.2 _ (p _ H.least.1)
    obtain rfl := Check.ext H j m (fun x => (e x).trans (s x).symm)
    exact ⟨l,n,p _ H.least.1,j,z,⟨len,fun _ _ h => sub _ (r _ _ h)⟩,
      ⟨(e n).mpr (.inr rfl),fun _ => (e _).mp⟩,w⟩
  rintro ⟨l,n,_,m,q,u,s,w⟩
  exact ⟨l,n,m,u.1,before_succ (PairLex.member_ord (omega_ord H) q) s,w⟩

def Evaluates (H : HeadData V) (P a d t f v x : U) :=
  Mem V v d ∧ FormulaFor H P f v ∧
  ∀ y, Mem V y P → (Mem V y x ↔ Mem V y a ∧
    ∃ w, Mem V w d ∧ Val.Bounded.Grows V H.omega a v y w ∧ Graph.Entry V t f w)

theorem evaluates_small (H : HeadData V) (P : U)
    (a : Term Γ l') (b : Term Γ d') (c : Term Γ t')
    (e : Term Γ f') (v : Term Γ v') (w : Term Γ x') :
    Def V Γ (fun x => Evaluates H P (l' x) (d' x) (t' x) (f' x) (v' x) (x' x)) := by
  refine (Def.mem v b).and ((formula_small H P e v).and (all_in (.const P) ?_))
  intro Y Δ π m i l
  refine (Def.mem l (m.term w)).iff ((Def.mem l (m.term a)).and (some_in (m.term b) ?_))
  intro Z Θ ρ h k q
  let r := m.trans h
  exact (grows_small H (r.term a) (r.term v) (h.term l) q).and
    (Def.entry (r.term c) (r.term e) q)

def Description (V : ℕ → U → U → Prop) (a d t f v x : U) :=
  Levels.Legal V (Truth.tests V) a d f v ∧
  Levels.Defines V (Truth.tests V) a d t f v x

theorem evaluates_iff (H : HeadData V) (s : Store H P) (l : Mem V a P)
    (mx : Mem V x P) (r : Truth.RowTest V a d t) :
    Evaluates H P a d t f v x ↔ Description V a d t f v x := by
  have ok := legal_iff (f:=f) (v:=v) H r (s.trans _ l)
  constructor
  · rintro ⟨m,q,e⟩
    refine ⟨ok.mpr ⟨m,q⟩,fun y => ?_⟩
    by_cases b : Mem V y P
    · exact (e y b).trans (and_congr Iff.rfl (exists_congr fun _ =>
        and_congr Iff.rfl (and_congr (Val.Bounded.grows_iff H ((r.1.1 _).mp m) _) Iff.rfl)))
    exact iff_of_false (fun h => b (s.trans _ mx _ h)) (fun h => b (s.trans _ l _ h.1))
  rintro ⟨h,e⟩
  exact ⟨h.1,(ok.mp h).2,fun y _ => (e y).trans (and_congr Iff.rfl
    (exists_congr fun _ => and_congr Iff.rfl
      (and_congr (Val.Bounded.grows_iff H ((r.1.1 _).mp h.1) _).symm Iff.rfl)))⟩

theorem description_unique (H : HeadData V)
    (s : Description V a d t f v x) (r : Description V a d t f v y) : x=y :=
  Check.ext H _ _ fun i => (s.2 i).trans (r.2 i).symm

theorem Tower.at_next (S : Tower H P q) (e : Levels.Before V i j) (m : Levels.Through V q j)
    (d : Description V (S.L i) (S.D i) (S.T i) f v x) : Mem V x (S.L j) := by
  obtain ⟨y,p,h⟩ := (S.step e m).2 _ _ d.1
  exact description_unique H (x:=y) ⟨d.1,h⟩ d ▸ p

#print axioms syntax_small
#print axioms evaluates_iff
#print axioms Tower.at_next
end GapStudy.GapNext

