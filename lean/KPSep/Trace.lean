import KPSep.Pairing

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

/-! Separating the readout bits of a total, single-valued
Σ₂ definition whose values admit real codes. It is important
that the definitions need only be complementary on ω. -/

def Binary2 (V : Relation U) (P : U → U → Prop) :=
  E2 V (up {id} id) (fun z : U × U => P z.1 z.2)

theorem Binary2.read {R : U → U → Prop} (e : Binary2 V R) (a : Term Γ f) (b : Term Γ f0) :
    E2 V Γ (fun x => R (f x) (f0 x)) := E2.comp e (add_map (one_map a) b)

def Writes (M : Codec V w) (P B : U → U → Prop) (n : U) :=
  ∃ i j, M.atN n i j ∧ ∃ x, P i x ∧ B x j

theorem check_atN (M : Codec V w) (a : Term Γ f) (b : Term Γ f0) (c : Term Γ f1) :
    Def V Γ (fun x => M.atN (f x) (f0 x) (f1 x)) := M.test a b c

variable [Nonempty U] (M : KP V)
    {R B : U → U → Prop} {A : Codec V w}
include M

theorem bit_def (a : Codec V w) (p : Binary2 V R)
    (e : Def V (up {id} id) (fun z : U × U => B z.1 z.2)) :
    E2 V {id} (Writes a R B) := by
  unfold Writes
  refine E2.exists' M (E2.exists' M
    (E2.and M (E2.of_pos (E1.bounded (by kp_form))) (E2.exists' M (E2.and M ?_ ?_))))
  · exact p.read (((Term.snd _ id).fst id).fst id) (.snd _ _)
  exact E2.of_pos (E1.bounded (e.comp _ (add_map (one_map (.snd _ _))
    ((Term.snd _ id).fst id))))

theorem bits_exist (A : Codec V w) (sep : Delta2 V w) (p : Binary2 V R)
    (total : TotalOn V w R) (single : SingleOn V w R)
    (q : Def V (up {id} id) (fun z : U × U => B z.1 z.2)) :
    ∃ r, ∀ n i j x, A.atN n i j → R i x → (Mem V n r ↔ B x j) := by
  have k (n i j x : U) (a : A.atN n i j) (t : R i x) (D : U → U → Prop) :
      Writes A R D n ↔ D x j := by
    refine ⟨?_,fun e => ⟨_,_,a,_,t,e⟩⟩
    rintro ⟨_,_,v,z,y,m⟩
    obtain ⟨rfl,rfl⟩ := A.one a v
    exact single (A.typed a).2.1 y t ▸ m
  obtain ⟨r,l⟩ := sep _ _ (bit_def M A p q)
    (bit_def M A p (B:=fun x j => ¬ B x j) q.neg) (by
      intro n m
      obtain ⟨i,j,g⟩ := A.full _ m
      obtain ⟨x,z⟩ := total _ (A.typed g).2.1
      rw [k n i j x g z,k n i j x g z]
      exact not_not.symm)
  exact ⟨r,fun n i j x a t =>
    (l _).trans ((and_iff_right (A.typed a).1).trans (k n i j x a t _))⟩

#print axioms bits_exist

end
end GapStudy.Separation
