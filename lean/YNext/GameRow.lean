import YNext.GameRows

/-! Single-row induction for marked positions in the bare cutoff.
The induction is internal in the actual block number. -/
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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}

variable {n₀ p₀ q₀ : B.N}


def KeptBlock (m : ℕ) (s : B.O) (r j : B.N) (d : B.O) :=
  Previous B.A (sheet s) r j (sheet d) ∧
    ∀ i, listed s i →
      stamp m d (prev B.A (block B.A (sheet s) r j) i)=stamp m s i

theorem view_KeptBlock (m : ℕ) (h : Object B Γ u) (p : Number B Γ x)
    (q : Number B Γ y) (l : Object B Γ v) :
    Def B.H Γ (fun z => KeptBlock m (u z) (x z) (y z) (v z)) := by
  unfold KeptBlock
  inside_form

theorem first_block (s : B.O) (r : B.N) (m : ℕ) : KeptBlock m s r 0 s :=
  ⟨.inl ⟨rfl,rfl⟩,fun _ _ => by rw [prev_zero]⟩

theorem next_block (a : Use m s (block B.A (sheet s) r j) g d) :
    KeptBlock m s r (j+1) d :=
  ⟨.inr ⟨j,rfl,a.reply⟩,fun _ h => by rw [prev_next];exact a.old _ h⟩

def Provided (T : Case.Table B) (R : Table B (m+1)) (s : B.O) (r : B.N) :=
  ∀ j d, KeptBlock m s r j d → Clear T R d →
    Gate B.A (block B.A (sheet s) r j) (sheet s) → ∃ g, Call R s (block B.A (sheet s) r j) g

theorem Clear.blocks (a : Clear T R s) (z : Game T R) (h : Usual B.A (sheet s) r)
    (u : Provided T R s r) (e : 0<pivot B.A r) :
    ∀ j, ∃ d, KeptBlock m s r j d ∧ Clear T R d := by
  have b : Numeric (fun j => ∃ d, KeptBlock m s r j d ∧ Clear T R d) := by
    apply z.numeric
    intro Y Γ x p q
    game_form
  apply Case.walk _ b
  · exact ⟨s,first_block ..,a⟩
  rintro j ⟨d,t,w⟩
  obtain ⟨g,c⟩ := u j d t w (h.gate a.1.live e j)
  obtain ⟨d',p,q⟩ := a.play c
  rw [←add_one]
  exact ⟨d',next_block p,q⟩

theorem Clear.single (a : Clear T R s) (z : Game T R) (h : Usual B.A (sheet s) r)
    (u : Provided T R s r) :
    T.good (append B.A (raw B.A (sheet s)) r) := by
  apply T.rule_all
  intro i
  rcases (zero_bound B.A (pivot B.A r)).eq_or_lt with l|l
  · rw [zero_row B.A _ _ _ l.symm,a.1.live.2.2.canonical]
    exact a.good
  obtain ⟨j,k,v⟩ := one_of_blocks B.A (sheet s) r i
  obtain ⟨d,h₀,p⟩ := a.blocks z h u l j
  rw [v,←h₀.1.table a.1.live]
  exact T.take p.1.live.2.2.canonical p.good k

#print axioms Clear.single
end
end YNext.Inside.Language
