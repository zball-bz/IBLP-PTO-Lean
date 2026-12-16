import GapNext.InteriorWO

/-! Even adding any finite list of individually valid open-order assertions to the single clock cannot reach the full open ordinal. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}

namespace Flight

structure Stage (d : ℕ) where
  orders : List Declared.Order
  valid : ∀ Q∈orders, proves (loose d) Q

def start (d : ℕ) : Stage d := ⟨[],fun _ h => (List.not_mem_nil h).elim⟩

namespace Stage
variable (L : Stage d₀)

def rows := chartOnce d₀ :: L.orders.map Original.wo
def language := Fragment.theory L.rows
noncomputable def rank := pto L.language

theorem typed (p) (h : p∈L.rows) : p.firstOrder := by
  rcases List.mem_cons.mp h with rfl|t
  · exact once_pure (n:=d₀) (.inr rfl)
  obtain ⟨Q,_,rfl⟩ := List.mem_map.mp t
  exact Original.first Q

theorem small : Fragment.Local d₀ L.rows := by
  have h (l : List Declared.Order) (f : ∀ Q∈l, proves (loose d₀) Q) :
      Fragment.Local d₀ (l.map Original.wo) := by
    induction l with
    | nil =>
      exact fun _ _ => ⟨[],fun _ _ _ _ h => (List.not_mem_nil h).elim⟩
    | cons Q l ih =>
      intro X V S v
      exact Fragment.together (Fragment.located Q (f _ List.mem_cons_self) S v)
        (ih (fun _ m => f _ (List.mem_cons_of_mem _ m)) S v)
  intro X V S u
  exact Fragment.together (single d₀ S u) (h L.orders L.valid S u)

theorem below : L.rank<pto (loose d₀) := Fragment.strict L.typed L.small

theorem separation :
    ∃ P : Presentation, NoSearch P.index ∧ proves (loose d₀) (Declared.ofFull P) ∧
      ¬proves L.language (Declared.ofFull P) ∧ L.rank<(Declared.ofFull P).otp :=
  Fragment.separates L.typed L.small

theorem above {Q : Declared.Order} (e : Q∈L.orders) : proves L.language Q := by
  apply (proof_iff (fun _ h => h.elim (fun b => b.first) (L.typed _)) _).mpr
  exact fun W h => h _ (.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem e)))

theorem sound {Q : Declared.Order} (e : proves L.language Q) : proves (loose d₀) Q := by
  apply (proof_iff (fun _ h => loose_pure h) _).mpr
  intro X _ W h
  obtain ⟨M,a⟩ := (loose_models _).mp h
  apply (proof_iff (fun _ h => h.elim (fun b => b.first) (L.typed _)) _).mp e W
  rintro p (b|u)
  · exact h _ (.inl b)
  rcases List.mem_cons.mp u with rfl|m
  · exact fun _ _ _ => (chartOnce_real M.toHeadData).mpr
      (Endpoint.OpenBand.omega_of_loose _ a)
  obtain ⟨R,f,rfl⟩ := List.mem_map.mp m
  exact (proof_iff (fun _ u => loose_pure u) _).mp (L.valid _ f) W h

#print axioms separation
end Stage
end Flight
end GapStudy.GapNext.Offset
