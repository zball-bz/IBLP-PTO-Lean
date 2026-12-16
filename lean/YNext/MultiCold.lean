import YNext.MultiScan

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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}
open Hull (Core Low Rich)
variable {δ : Hull.Gate B} {n₀ p₀ q₀ : B.N}


def Joins (δ : Hull.Gate B) (m : ℕ) (s : B.O) (r : B.N) (d : B.O) :=
  sheet d=shortStep B.A (sheet s) r ∧ Added s d (placeAt δ m s (pivot B.A r))

def Cap (δ : Hull.Gate B) (m : ℕ) (s : B.O) (r : B.N) :=
  Aligned δ m s r ∧ ¬start B.A (sheet s) (center B.A r)

def Heating (T : Case.Table B) (R : Table B (m+1)) (δ : Hull.Gate B)
    (U : Moment B (m+1)) :=
  ∀ s r d, Clear T R s → Cap δ m s r → Joins δ m s r d →
    slot B.A (sheet s) (center B.A r)=0 → placeAt δ m s (center B.A r)=U → Clear T R d

theorem view_Joins (δ : Hull.Gate B) (m : ℕ) (h : Object B Γ u) (p : Number B Γ x)
    (b : Object B Γ v) : Def B.H Γ (fun z => Joins δ m (u z) (x z) (v z)) := by
  unfold Joins
  vector_form

theorem view_Cap (δ : Hull.Gate B) (m : ℕ) (h : Object B Γ u) (p : Number B Γ x) :
    Def B.H Γ (fun z => Cap δ m (u z) (x z)) := by
  unfold Cap
  vector_form

theorem view_Heating (T : Case.Table B) (h : Knows B Γ F) (δ : Hull.Gate B) (p : Seen B Γ t₁) :
    Def B.H Γ (fun z => Heating T (F z) δ (t₁ z)) := by
  unfold Heating
  vector_game

theorem Joins.good (v : Joins δ m s r d) (x₀ : Aligned δ m s r)
    (a : Clear T R s) (z₀ : Game T R) (l₀ : Locked T R δ) : Good T d := by
  rw [Good,v.1,(x₀.work.writes a.1.live).stamp.rows]
  exact x₀.good z₀ l₀ a

theorem Cap.install (h : Cap δ m s r) (a : Lawful m s) : ∃ d, Joins δ m s r d :=
  h.1.attach a h.2

theorem Cap.cold (h : Cap δ m s r) (a : Clear T R s) (z₀ : Game T R)
    (l₀ : Locked T R δ) (e : slot B.A (sheet s) (center B.A r)≠0) (b : Joins δ m s r d) :
    Clear T R d := by
  let X := fun d => ∃ s r, Clear T R s ∧ Cap δ m s r ∧ Joins δ m s r d ∧
    slot B.A (sheet s) (center B.A r)≠0
  have f₀ : Internal X := by
    apply z₀.internal
    intro Y Γ u p q
    unfold X
    vector_game
  refine clear_of f₀ ⟨s,r,a,h,b,e⟩ b.2.legal ?_ ?_
  · rintro d ⟨s,r,a,h,v,_⟩
    exact v.good h.1 a z₀ l₀
  rintro d ⟨s,r,a,h,v,e⟩ k g c
  obtain ⟨f,t⟩ := v.2.receive a z₀ c
  have gate := c.1.1
  have u := c.1.2.1
  rw [v.1] at gate u
  have q := h.1.work.receive e gate t.receipt (t.blue a.1)
  have y : Cap δ m f (baseRow B.A k (sheet s)) := by
    refine ⟨h.1.scan a.1 t q,?_⟩
    rw [q.cold_center e,(q.got.icon q.work.central.right).start]
    exact h.2
  obtain ⟨l,p⟩ := y.install t.result.1
  have m₀ := p.2
  rw [Aligned.fixed_pay t q] at m₀
  refine ⟨l,t.silent v.2 m₀ (by rw [v.1];exact (h.1.work.silent a.1.live e).idle) ?_,
    f,_,t.result,y,p,q.stable e⟩
  rw [v.1,p.1]
  exact q.silent_step e gate u t.low

#print axioms Cap.cold
#print axioms view_Heating

structure ChainMarks (δ : Hull.Gate B) (m : ℕ) (s : B.O) (x i : B.N) (d : B.O) : Prop where
  sheet_eq : sheet d=chain B.A (sheet s) x i
  carry : Carries m s d
  fresh : ∀ j, j< i → listed d (nxt B.A (sheet s)+j) ∧
    stamp m d (nxt B.A (sheet s)+j)=placeAt δ m s (pivot B.A (laterRow B.A (sheet s) x j))

theorem view_ChainMarks (δ : Hull.Gate B) (m : ℕ) (h : Object B Γ u)
    (p : Number B Γ x) (q : Number B Γ y) (k : Object B Γ v) :
    Def B.H Γ (fun z => ChainMarks δ m (u z) (x z) (y z) (v z)) := by
  have t : Def B.H Γ (fun z => sheet (v z)=chain B.A (sheet (u z)) (x z) (y z) ∧
      Carries m (u z) (v z) ∧ ∀ j, j<y z → listed (v z) (nxt B.A (sheet (u z))+j) ∧
        stamp m (v z) (nxt B.A (sheet (u z))+j)=
          placeAt δ m (u z) (pivot B.A (laterRow B.A (sheet (u z)) (x z) j))) := by
    vector_form
  exact t.congr fun _ => ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun p => ⟨p.sheet_eq,p.carry,p.fresh⟩⟩

theorem chain_zero_marks (δ : Hull.Gate B) (s : B.O) (r : B.N) (m : ℕ) :
    ChainMarks δ m s r 0 s :=
  ⟨(chain_zero B.A (sheet s) r).symm,Carries.refl m s,fun _ h => (h.not_ge (zero_bound _ _)).elim⟩
end
end YNext.Inside.Language.Multi
