import KPLevels.RankSentence
import KPLevels.KLower

/-! Same-code comparison from the ranking principle in L to
conditional two-block separation in the ambient KP theory.
The expanded universe does not have to satisfy V=L. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula OneY.PairPTO
namespace Schema
variable {p : Formula}

def RankedL : Set Formula := insert rankAll Marked
def DeltaK : Set Formula := KNamed ∪ PairedTwo
def SigmaK : Set Formula := KNamed ∪ FullTwo

theorem ranked_pure (h : p ∈ RankedL) : p.firstOrder :=
  Or.elim h (fun e => e.symm ▸ rankAll_first) marked_first

theorem delta_pure (h : p ∈ DeltaK) : p.firstOrder := h.elim named_first paired_pure
theorem sigma_pure (h : p ∈ SigmaK) : p.firstOrder := h.elim named_first full_pure

theorem omega_unique (M : KP V) (m : Head.Omega V w) (n : Head.Omega V x) : w=x :=
  M.facts.ext _ _ fun y => ⟨m.2 _ n.1 y,n.2 _ m.1 y⟩

variable [Nonempty U]

theorem ambient_to_ranked (h : Models V DeltaK) :
    ∃B : DoubleHead V, V=B.target ∧ Models B.source RankedL := by
  have k : Models V KNamed := fun _ l => h _ (.inl l)
  obtain ⟨B,t⟩ := head_of_named k
  have tag : Head.Named V 7 B.H.omega := by
    have r (x) : V 7 x x=B.target 7 x x := congrFun (congrFun (congrFun t 7) x) x
    exact fun x => (r _).to_iff
  have s := (paired_models tag).mp (fun _ e => h _ (.inr e))
  obtain ⟨M,w,b,n,q⟩ := k_models.mp (forget_K k)
  obtain rfl := omega_unique M n B.H.least
  have v := B.H.inner_ranking s q B.least
  refine ⟨B,t,?_⟩
  rintro p (rfl|m)
  · exact (rankAll_valid (V:=B.source) (a:=B.a) (w:=B.H.natural)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)).mpr (fun d r u e => v d r u ⟨e.irrefl,e.trans,e.total⟩)
  exact B.marked _ m

theorem sigma_delta (h : Models V SigmaK) : Models V DeltaK := by
  have k : Models V KNamed := fun _ l => h _ (.inl l)
  obtain ⟨_,w,_,_,_,_,_,t⟩ := named_models.mp k
  have n : Head.Named V 7 w := fun x => (t _ _).2.2.2.1
  have s := (full_models n).mp fun _ e => h _ (.inr e)
  intro p m
  exact m.elim (k _) ((paired_models n).mpr s.delta _)

omit [Nonempty U] in
theorem ranked_to_delta {Q : Declared.Order} (q : Bare.proves RankedL Q) :
    Bare.proves DeltaK Q := by
  apply (Bare.proof_iff (fun _ h => delta_pure h) Q).mpr
  intro U _ V h
  obtain ⟨B,t,g⟩ := ambient_to_ranked h
  letI : Nonempty (Obj V) := ⟨B.H.natural⟩
  have p := (Bare.proof_iff (fun _ h => ranked_pure h) Q).mp q B.source g
  rw [t]
  exact B.carry _ p

omit [Nonempty U] in
theorem delta_to_sigma {Q : Declared.Order} (q : Bare.proves DeltaK Q) :
    Bare.proves SigmaK Q := by
  apply (Bare.proof_iff (fun _ h => sigma_pure h) Q).mpr
  intro U _ V h
  exact (Bare.proof_iff (fun _ h => delta_pure h) Q).mp q V (sigma_delta h)

omit [Nonempty U] in
theorem ranked_bound : Bare.pto RankedL ≤ Bare.pto DeltaK ∧
    Bare.pto DeltaK ≤ Bare.pto SigmaK :=
  ⟨Bare.pto_le fun _ p => Bare.otp_le (ranked_to_delta p),
    Bare.pto_le fun _ p => Bare.otp_le (delta_to_sigma p)⟩

#print axioms ambient_to_ranked
#print axioms ranked_to_delta
#print axioms ranked_bound
end Schema
end
end GapStudy.Separation
