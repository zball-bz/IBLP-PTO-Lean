import YNext.TightTail

/-! A finite tail of externally prescribed length, including all
three slots at each point. The only omitted mobile positions of
band zero cannot appear at a genuine marked vertex. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)} {a : Clock.Ord B} {t l₀ : ℕ} {o : Fin 3}


theorem Wired.row (h : Wired R) (T : Case.Table B) (g : Fin 3→Moment B (m+1))
    (strict : StrictMono g) :
    ∃ S : Table B (m+1), Wired S ∧ (∀ j, SolvedAt T S (g j)) ∧
       ∀ V, V<g 0 → SolvedAt T R V → SolvedAt T S V := by
  have h₀ := strict (by decide : (0:Fin 3)<1)
  have h₁ := strict (by decide : (1:Fin 3)<2)
  let R₀ := nextAt T R (g 0)
  let R₁ := nextAt T R₀ (g 1)
  let R₂ := nextAt T R₁ (g 2)
  refine ⟨R₂,((h.next T _).next T _).next T _,?_,?_⟩
  · intro j
    fin_cases j
    · exact ((nextAt.written T R _).kept h₀).kept (h₀.trans h₁)
    · exact (nextAt.written T R₀ _).kept h₁
    exact nextAt.written T R₁ _
  intro V l q
  exact ((q.kept l).kept (l.trans h₀)).kept ((l.trans h₀).trans h₁)

theorem finite_pass (T : Case.Table B) (m : ℕ) (p : 0<m) (h : m-1<n) (t : ℕ) :
    ∃ R : Table B (m+1), Wired R ∧ (∀ V, Occurs V → SolvedAt T R V) ∧
      ∀ i, i<t → ∀ j, SolvedAt T R (tailAt B m i j) := by
  induction t with
  | zero =>
    obtain ⟨R,u,b⟩ := active_pass T m h
    exact ⟨R,u,b,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  | succ t ih =>
    obtain ⟨R,u,b,q⟩ := ih
    obtain ⟨S,z,e,v⟩ := u.row T _ (same_tail B m t)
    refine ⟨S,z,fun V w => v _ (before_tail p w _ _) (b V w),?_⟩
    intro i l j
    rcases (Nat.le_of_lt_succ l).lt_or_eq with f|rfl
    · exact v _ (across_tail B p f _ _) (q _ f _)
    exact e j

theorem Lawful.zero_digit (a : Lawful m s) (p : listed s i) (e : (stamp m s i).band=0) :
    (stamp m s i).digit=(stamp m s i).owner := by
  have d : Def B.H {Case.Val B} (fun i => listed s i → (stamp m s i).band=0 →
      (stamp m s i).digit=(stamp m s i).owner) := by
    have u := selfN B;inside_form
  refine Case.strong _ d.forget ?_ _ p e
  intro i ih n z
  by_cases b : i=0 ∨ start B.A (sheet s) i
  · exact ((a.node _ n).2 b).2.1
  have y := a.stem.parent _ n (lt_of_le_of_ne (zero_bound _ _) (fun e => b (.inl e.symm)))
  obtain ⟨o,⟨_,g,u⟩|⟨_,l,_⟩⟩ := (a.edge _ _ y).2 (fun h => b (.inr h))
  · have k := (ih _ y.lt y.left (g.trans z)).trans o
    rcases u with ⟨_,u⟩|⟨_,u⟩
    · exact (u.not_ge ((Moment.below _).trans_eq k.symm)).elim
    exact u.symm.trans k
  rw [z] at l
  exact (Fin.not_lt_zero _ l.lt).elim

def CoversClock (T : Case.Table B) (R : Table B (m+1)) (H : Moment B (m+1)) :=
  ∀ s, Lawful m s → ∀ i, listed s i → stamp m s i<H → SolvedAt T R (stamp m s i)

theorem compressed (T : Case.Table B) (m : ℕ) (p : 0<m) (h : m-1<n) (t : ℕ) :
    ∃ R : Table B (m+1), Wired R ∧ CoversClock T R (horizon B m t) := by
  obtain ⟨R,u,b,k⟩ := finite_pass T m p h (t+2)
  refine ⟨R,u,?_⟩
  intro s v i n y
  rcases prev_or_tail p y (v.zero_digit n) with e|⟨i,l,j,e⟩
  · exact b _ e
  rw [e]
  exact k _ (Nat.lt_succ_of_le l) _

#print axioms compressed
end
end YNext.Inside.Language
