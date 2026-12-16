/-
Some proof steps adapted from BareGap/Spectrum in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareBack

/-! Failing the additional collection sentence may be required
without losing or gaining a single WO theorem of the open theory. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open OneY.PairPTO.Calibration
variable {n : ℕ} {φ : Formula}

def deny (n : ℕ) : Set Formula := insert (Syntax.atBlock n Syntax.collectAx).neg (loose n)

theorem deny_pure (e : φ ∈ deny n) : φ.firstOrder := by
  rcases e with rfl|h
  · exact Syntax.at_first _ Syntax.collect_first
  exact loose_pure h

theorem Chain.negative (S : Chain V n) :
    ∀ p ∈ deny n, Valid S.rel (fun _ => True) p := by
  rintro p (rfl|e)
  · intro σ ζ _
    change ¬(Syntax.atBlock n Syntax.collectAx).Real S.rel (fun _ => True) σ ζ
    intro h
    apply S.failure
    obtain ⟨a,b,c,k,l,r,q⟩ := (show
        ∃ a b c, S.rel 5 a a ∧ S.rel 3 b b ∧ Check.NatAt S.rel (n+1) c ∧
          Syntax.collectAx.Real S.rel (fun _ => True)
            (update (update (update σ 2 a) 3 b) 4 c) ζ from by
      simpa (disch := decide) only [Syntax.atBlock,Real,tag,Check.numeral_real,
        update_self,update_of_ne] using h)
    obtain rfl := (S.core.nameHeight a).mp k
    obtain rfl := (S.core.nameA b).mp l
    obtain rfl := Check.unique S.core _ r S.index
    exact (Syntax.collect_real S.core (by simp) (by simp)).mp q
  exact S.counter.1 _ e

theorem loose_iff_holds (n : ℕ) (Q : Declared.Order) :
    proves (loose n) Q ↔ ∀ {U : Type} {V : ℕ → U → U → Prop} (M : Ground V),
      NoBound M.toHeadData (n+2) → Holds M.toHeadData Q := by
  rw [proof_iff (fun _ h => loose_pure h)]
  constructor
  · intro pr U W M g
    letI : Nonempty U := ⟨M.omega⟩
    exact (valid_wo _ _).mp (pr W ((loose_models _).mpr ⟨M,g⟩))
  intro h U _ W m
  obtain ⟨M,g⟩ := (loose_models _).mp m
  exact (valid_wo M.toHeadData _).mpr (h M g)

theorem conservative (n : ℕ) (Q : Declared.Order) :
    proves (deny n) Q ↔ proves (loose n) Q := by
  constructor
  · intro d
    apply (loose_iff_holds n Q).mpr
    intro U V M s
    obtain ⟨R,r,_⟩ := Check.in_omega M.toHeadData (n+1)
    let S : Chain V n := ⟨M,R,r,(one_instance M r).2.1.mp s⟩
    apply S.back
    apply (valid_wo S.core Q).mp
    exact sound d (fun _ r => (Set.notMem_empty _ r).elim) S.negative
  exact transfer (fun _ h => loose_pure h) (fun _ h => deny_pure h)
    (fun v q e => v q (.inr e))

theorem deny_eq (n : ℕ) : types (deny n)=types (loose n) ∧ pto (deny n)=pto (loose n) := by
  have a : types (deny n)=types (loose n) :=
    Set.ext fun _ => exists_congr fun Q => and_congr (conservative n Q) Iff.rfl
  exact ⟨a,by rw [pto,pto,a]⟩

theorem dichotomy (n : ℕ) :
    (∀ Q : Declared.Order, proves (deny n) Q ↔ proves (loose n) Q) ∧
    (∀ φ, Derives (Readback.thin ∅) (oneMore n) φ ↔ Derives (Readback.thin ∅) (plus (n+2)) φ) ∧
    pto (oneMore n)=OneY.PairPTO.seedRank (n+3) ∧
    pto (deny n)=pto (loose n) :=
  ⟨conservative n,one_more n,(collect_seed n).2,(deny_eq n).2⟩

#print axioms Chain.negative
#print axioms conservative
#print axioms deny_eq
#print axioms dichotomy
end OmegaY.PTO.Gap.Thin.Bare.Reglue
