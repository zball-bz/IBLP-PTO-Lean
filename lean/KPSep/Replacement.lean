import KPSep.Trace

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

namespace KP
variable (M : KP V) [Nonempty U] {R : U → U → Prop}
include M

theorem replacement (l : Head.Omega V w) (s : Delta2 V w)
    (c : Names V a w g) (p : Binary2 V R) (d : TotalOn V w R) (u : SingleOn V w R)
    (b : ∀ i x, Mem V i w → R i x → Mem V x a) : ∃ f, GraphOf V w R f := by
  obtain ⟨A⟩ := M.codec l
  obtain ⟨r,e⟩ := bits_exist M A s p d u (B:=Graph.Entry V g) (by kp_form)
  let Q := fun i x => ∀ j, Mem V j w → ∀ n, Mem V n w →
    A.atN n i j → (Mem V n r ↔ Graph.Entry V g x j)
  have t : D1 V (up {id} id) (fun z : U × U => Q z.1 z.2) := by
    apply D1.bounded
    unfold Q
    kp_form
  obtain ⟨f,h⟩ := M.relation w a t
  refine ⟨f,fun i x => (h i x).trans (and_congr_right fun qi => ?_)⟩
  constructor
  · rintro ⟨m,v⟩
    obtain ⟨y,q⟩ := d _ qi
    have a : x=y := by
      refine c _ _ m (b i y qi q) ?_
      intro j k
      obtain ⟨n,z⟩ := A.all qi k
      exact (v _ k _ (A.typed z).1 z).symm.trans (e _ _ _ _ z q)
    exact a.symm ▸ q
  intro v
  exact ⟨b _ _ qi v,fun _ _ _ _ z => e _ _ _ _ z v⟩

theorem replace_process (l : Head.Omega V w) (s : Delta2 V w)
    (c : Names V a w g) (R : Process V) (b : ∀ x, R.ok x → Mem V x a) :
    ∃ f, GraphOf V w (R.Value w) f :=
  M.replacement l s c (R.code M w) (R.total M l) (R.single M l)
    (fun _ _ h v => b _ (v.ok h))

#print axioms replacement
#print axioms replace_process
end KP

end
end GapStudy.Separation
