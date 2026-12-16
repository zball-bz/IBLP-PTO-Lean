import Carry.BareCounter

/-! Unconditional independence of the specified instance over the
open theory. Existence of models follows from the published strict
increase of the WO ordinals and first-order completeness. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open OneY.PairPTO.Calibration
variable {n : ℕ}

theorem exists_positive (n : ℕ) :
    ∃ (U : Type) (V : ℕ → U → U → Prop) (M : Ground V), Global M.toHeadData (n+1) := by
  by_contra none
  have all : ∀ (Q : Declared.Order), proves (plus (n+1)) Q := by
    intro Q
    apply (plus_iff _ _).mpr
    intro U V M g
    exact (none ⟨U,V,M,g⟩).elim
  have lt := strict_growth (i:=n+1) (j:=n+2) (by omega) (by omega)
  exact lt.not_ge (pto_le fun Q _ => otp_le (all Q))

theorem build_chain (M : Ground V) (g : Global M.toHeadData (n+2)) : Nonempty (Chain V n) := by
  obtain ⟨R,v,_⟩ := Check.in_omega M.toHeadData (n+1)
  have h := one_instance M v
  exact ⟨⟨M,R,v,h.2.1.mp (h.2.2.mp g).1⟩⟩

theorem separation (n : ℕ) :
    ∃ (U : Type) (V : ℕ → U → U → Prop) (_M : Ground V),
      (∀ p ∈ loose n, Valid V (fun _ => True) p) ∧
      ¬Valid V (fun _ => True) (Syntax.atBlock n Syntax.collectAx) := by
  obtain ⟨U,V,M,g⟩ := exists_positive (n+1)
  obtain ⟨S⟩ := build_chain (n:=n) M g
  exact ⟨S.Obj,S.rel,S.ground,S.counter⟩

theorem independent (n : ℕ) :
    ¬Derives (Readback.thin ∅) (loose n) (Syntax.atBlock n Syntax.collectAx) ∧
    ¬Derives (Readback.thin ∅) (loose n) (Syntax.atBlock n Syntax.collectAx).neg := by
  constructor
  · intro d
    obtain ⟨U,V,M,h,l⟩ := separation n
    exact l (sound d (fun _ r => (Set.notMem_empty _ r).elim) h)
  intro d
  obtain ⟨U,V,M,g⟩ := exists_positive (n+1)
  letI : Nonempty U := ⟨M.omega⟩
  have h := (one_more_models (V:=V) n).mpr ((plus_models _).mpr ⟨M,g⟩)
  have neg := sound d (fun _ r => (Set.notMem_empty _ r).elim)
    (fun p e => h p (.inr e))
  let σ := fun _ : ℕ => M.omega
  let ζ := fun (_ : ℕ) (_ : U) => False
  exact neg σ ζ (fun _ => trivial) (h _ (.inl rfl) σ ζ (fun _ => trivial))

theorem strict_sentences (n : ℕ) :
    ∃ p : Formula, p.firstOrder ∧ Derives (Readback.thin ∅) (minus (n+2)) p ∧
    ¬Derives (Readback.thin ∅) (loose n) p := by
  refine ⟨_,Syntax.at_first n Syntax.collect_first,?_,(independent n).1⟩
  apply (sentences (by omega : 0<n+2) _).mpr
  exact (one_more n _).mp (.hyp (.inl rfl))

#print axioms exists_positive
#print axioms separation
#print axioms independent
#print axioms strict_sentences
end OmegaY.PTO.Gap.Thin.Bare.Reglue
