/-
Adapted from OneYTruth/BareGap/Interval.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.Windowed

/-! Comprehension and the outer axioms require only cofinally many usable levels below the cut. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Limit H} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

structure Local (H : HeadData V) (b : Limit H) (S : Names.System (Index H k) X)
    (P : ℕ → S.Obj → S.Obj → Prop) where
  member : Mem P = S.mem
  zero : Live H b (beginIndex H k)
  cover : ∀ x, ∃ i, Live H b i ∧ x ∈ S.level i
  define : ∀ {i j : Index H k}, Live H b i → i < j → ∀ {p : Formula}, Matrix false p → ∀ σ : ℕ → S.level i,
    ∃ y ∈ S.level j, ∀ x, S.mem x y ↔
      ∃ z : S.level i, z.val = x ∧ NotationAt.holds S i (update σ 0 z) p
  least : S.Minima

namespace Local
variable (B : Local H b S P) {D : (S.Obj → Prop) → Prop}
    {σ : ℕ → S.Obj} {ζ : ℕ → S.Obj → Prop}
include B

theorem fit (σ : ℕ → S.Obj) (n : ℕ) :
    ∃ i, Live H b i ∧ ∀ j, j < n → σ j ∈ S.level i := by
  induction n with
  | zero => exact ⟨_,B.zero,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨i,a,h⟩ := ih
    obtain ⟨l,d,m⟩ := B.cover (σ n)
    refine ⟨max i l,a.max d,fun j hj => ?_⟩
    rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with t|rfl
    · exact S.nested (le_max_left _ _) (h j t)
    exact S.nested (le_max_right _ _) m

theorem comprehend {p : Formula} (m : Matrix true p) (k : ℕ)
    (bound : ∀ i, (∀ j, j < k → σ j ∈ S.level i) →
      ∀ x, p.Real P D (update σ 0 x) ζ → x ∈ S.level i) :
    ∃ y, ∀ x, Mem P x y ↔ p.Real P D (update σ 0 x) ζ := by
  let n := max 1 (max k p.bound)
  obtain ⟨i,a,h⟩ := B.fit σ n
  let τ : ℕ → S.level i := fun j =>
    if l : j < n then ⟨σ j,h j l⟩ else ⟨σ 0,h 0 (by unfold n; omega)⟩
  let e : S.level i ↪ S.Obj := ⟨Subtype.val,Subtype.val_injective⟩
  have faithful : ∀ x y, Mem (signed S i) x y ↔ Mem P (e x) (e y) := by
    rw [B.member]; exact fun _ _ => Iff.rfl
  have down : ∀ y z, Mem P z (e y) → ∃ x, e x = z := by
    rw [B.member]; exact fun y z hz => ⟨⟨z,S.transitive hz y.property⟩,rfl⟩
  have step (z : S.level i) : NotationAt.holds S i (update τ 0 z) p ↔
      p.Real P D (update σ 0 z.val) ζ := by
    apply Iff.trans (m.absolute e faithful down
      (ρ := e ∘ update τ 0 z) (E := D) (θ := ζ) (fun _ => rfl))
    refine (Ren.identity p).transfer ?_ (fun _ _ => rfl)
    intro j hj
    have l : j < n := (free_lt hj).trans_le ((le_max_right _ _).trans (le_max_right _ _))
    by_cases b : j = 0
    · subst j; simp [e]
    simp [e,τ,l,update_of_ne b]
  obtain ⟨y,_,hy⟩ := B.define a (advance_gt H _) m.forget τ
  refine ⟨y,fun x => ?_⟩
  rw [B.member,hy]
  constructor
  · rintro ⟨z,rfl,t⟩
    exact (step z).mp t
  · intro t
    have k' : k ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have ok := bound i (fun j l => h j (l.trans_le k')) x t
    exact ⟨⟨x,ok⟩,rfl,(step ⟨x,ok⟩).mpr t⟩


theorem outer_axioms (inf : Valid P D infinityAx) {p : Formula} (b : Basic true p) :
    Valid P D p := by
  intro σ ζ ok
  cases b with
  | ext =>
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,bel,Real,update_self,
      update_of_ne]
    intro h
    exact S.extensional fun z => by rw [← B.member]; exact h z
  | empty =>
    obtain ⟨y,hy⟩ := B.comprehend (σ := σ) (ζ := ζ) (D := D)
      (.neg (.eq 0 0)) 0 (fun _ _ _ h => (h rfl).elim)
    refine ⟨y, (real_all _ _).mpr fun z => ?_⟩
    simp (disch := decide) only [Real,update_self,update_of_ne]
    exact fun m => (hy z).mp m rfl
  | pair =>
    let τ := update (update σ 1 (σ 0)) 2 (σ 1)
    obtain ⟨y,hy⟩ := B.comprehend (σ := τ) (ζ := ζ) (D := D)
      (p := alt (.eq 0 1) (.eq 0 2)) (.neg (.both (.neg (.eq _ _)) (.neg (.eq _ _)))) 3
      (by
        intro i h z t
        simp (disch := decide) only [real_alt,Real,update_self,update_of_ne] at t
        exact t.elim (fun e => e.symm ▸ h 1 (by decide)) (fun e => e.symm ▸ h 2 (by decide)))
    refine ⟨y,(real_all _ _).mpr fun z => ?_⟩
    simpa (disch := decide) only [real_iffF,real_alt,Real,bel,Mem,τ,update_self,update_of_ne]
      using hy z
  | union =>
    let τ := update σ 1 (σ 0)
    obtain ⟨y,hy⟩ := B.comprehend (σ := τ) (ζ := ζ) (D := D)
      (.bd 2 1 (by decide) (.mem 0 2)) 2 (by
        intro i h z t
        simp (disch := decide) only [bounded,bel,Real,update_self,update_of_ne] at t
        obtain ⟨w,m,l⟩ := t
        apply S.transitive (b := w)
        · rw [← B.member]; exact l
        · apply S.transitive (b := τ 1) _ (h 1 (by decide))
          rw [← B.member]; exact m)
    refine ⟨y,(real_all _ _).mpr fun z => ?_⟩
    simpa (disch := decide) only [real_iffF,bounded,Real,bel,Mem,τ,update_self,update_of_ne]
      using hy z
  | infinity => exact inf σ ζ ok
  | reg =>
    have r := S.regular B.least (σ 0)
    rw [← B.member] at r
    simpa (disch := decide) only [regAx,real_imp,real_all,Real,Mem,update_self,update_of_ne]
      using r
  | sep m f =>
    apply (real_select f).mpr
    obtain ⟨y,hy⟩ := B.comprehend (σ := σ) (ζ := ζ) (D := D)
      (.both (.mem 0 1) m) 2 (by
        intro i h z t
        apply S.transitive (b := σ 1) _ (h 1 (by decide))
        rw [← B.member]
        simpa (disch := decide) only [bel,Real,Mem,update_self,update_of_ne] using t.1)
    refine ⟨y,fun z => ?_⟩
    simpa (disch := decide) only [bel,Real,Mem,update_self,update_of_ne] using hy z


end Local
#print axioms Local.outer_axioms

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

