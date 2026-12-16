import GapNext.IterateGuard

/-! A single sentence asks for an initial two-block certificate on a set covering every old object. All quantifiers in the test are first order. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling

namespace Narrow
variable {V : ℕ → U → U → Prop} {b : U}
  {σ : ℕ → U} {η : ℕ → U → Prop} {φ : Formula} {i k : ℕ}

def listBound : List Formula → ℕ
  | [] => 1
  | p::l => max (width p) (listBound l)

def bundle (k : ℕ) : List Formula → Formula
  | [] => .eq 0 0
  | p::l => (cover k p k).and (bundle k l)

theorem bundle_first (k : ℕ) (L : List Formula) : (bundle k L).firstOrder := by
  induction L with
  | nil => trivial
  | cons p l ih => exact ⟨cover_first _ _ _,ih⟩

theorem meaning_all {L : List Formula} (v : listBound L≤k) (e : σ k=b)
    (q : Nonempty (carrier V b)) (g : ∀ p∈L, p.firstOrder) :
    (bundle k L).Real V (fun _ => True) σ η ↔ Tables.Satisfies (thin V b) L := by
  induction L with
  | nil => simp [bundle,Tables.Satisfies,Real]
  | cons p l ih =>
    rw [listBound] at v
    rw [bundle,Real,covers (g _ List.mem_cons_self) ((le_max_left ..).trans v) e q,
      ih ((le_max_right ..).trans v) (fun _ m => g _ (List.mem_cons_of_mem _ m))]
    exact ⟨fun ⟨a,h⟩ x m => (List.mem_cons.mp m).elim (fun l => l ▸ a) (h _),
      fun h => ⟨h _ List.mem_cons_self,fun _ m => h _ (List.mem_cons_of_mem _ m)⟩⟩

def scope (L : List Formula) := listBound L+1

def script (L : List Formula) : Formula :=
  .ex (scope L) ((Formula.all 0 ((tag 9 0).imp (bel 0 (scope L)))).and
    (bundle (scope L) L))

def proof := script Tables.finiteBase
theorem script_first (L : List Formula) : (script L).firstOrder := ⟨⟨trivial,trivial⟩,bundle_first _ _⟩

theorem proof_first : proof.firstOrder := script_first _
structure Fragment (L : List Formula) (V : ℕ → U → U → Prop) (b : U) : Prop where
  old : ∀ x, V 9 x x → Mem V x b
  small : Tables.Satisfies (thin V b) L

theorem script_real (L : List Formula) (z : ∀ p∈L, p.firstOrder) (q : Nonempty (Old V)) :
    (script L).Real V (fun _ => True) σ η ↔ ∃ b, Fragment L V b := by
  have l : scope L≠0 := Nat.succ_ne_zero _
  simp only [script,Real,real_all,real_imp,tag,bel,update_self,update_of_ne l]
  have c (u : U) (h : ∀ x, V 9 x x → Mem V x u) : Nonempty (carrier V u) := by
    obtain ⟨x⟩ := q
    exact ⟨⟨_,h _ x.property⟩⟩
  apply exists_congr
  intro u
  constructor
  · rintro ⟨a,g⟩
    exact ⟨a,(meaning_all (Nat.le_succ _) (update_self ..) (c _ a) z).mp g⟩
  intro h
  exact ⟨h.old,(meaning_all (Nat.le_succ _) (update_self ..) (c _ h.old)
    z).mpr h.small⟩


abbrev Certificate := Fragment Tables.finiteBase (U:=U)
theorem proof_real (q : Nonempty (Old V)) :
    proof.Real V (fun _ => True) σ η ↔ ∃ b, Certificate V b :=
  script_real _ (fun _ m => Tables.pure m) q

#print axioms proof_real
end Narrow
end GapStudy.GapNext.Iterate
