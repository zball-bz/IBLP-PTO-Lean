import KPLevels.Requests

/-! A countable set closed under any fixed finite list of bounded
Skolem requests. Countability here is witnessed by a set injection
into the model's own omega. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem KP.numeric_packing (M : KP V) [Nonempty U] (u : Head.Omega V w) :
    Nonempty (Packing V w) := by
  obtain ⟨C⟩ := M.codec u
  obtain ⟨b,p⟩ := M.product w w
  let R := fun x i => ∃y, Mem V y w ∧ ∃z, Mem V z w ∧ Graph.Pair V x y z ∧ C.atN i y z
  have d : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by unfold R;kp_form
  have h : Nonempty (Labeling V b w) := by
    refine ⟨R,d,?_,?_⟩
    · intro x e
      obtain ⟨y,m,z,t,q⟩ := (p _).mp e
      obtain ⟨i,n⟩ := C.all m t
      exact ⟨i,(C.typed n).1,y,m,z,t,q,n⟩
    rintro x y _ _ _ _ ⟨i,_,j,_,e,t⟩ ⟨i',_,j',_,e',t'⟩
    obtain ⟨rfl,rfl⟩ := C.one t t'
    exact (M.facts.pair_eq e).trans (M.facts.pair_eq e').symm
  obtain ⟨L⟩ := h
  obtain ⟨g,q⟩ := L.pin M (M.omega_ord u)
  obtain ⟨x,s,_⟩ := u.1.1
  obtain ⟨y,t,e⟩ := u.1.2 _ s
  exact ⟨b,g,p,q,x,y,s,t,fun r => M.no_self _ (r ▸ (e _).mpr (.inr rfl))⟩

def Grants (H : Core V) (S : List (Request V)) (c l r x y z : U) :=
  Ask H 0 S r x y z ∧ ∀ u, Mem V u c → Ask H 0 S r x y u → Graph.Entry V l z u

theorem check_Grants [Nonempty U] (H : Core V) (S : List (Request V)) (a0 : Term Γ f0)
    (a1 : Term Γ f1) (a2 : Term Γ f2) (a3 : Term Γ f3) (a4 : Term Γ f4) (a5 : Term Γ f5) :
    Def V Γ (fun z => Grants H S (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z)) := by
  unfold Grants;kp_form

namespace Listed
variable (q0 : Listed V c l) (H : Core V) (S : List (Request V)) [Nonempty U]

def skolem : Tape V c where
  run := Grants H S c l
  test := check_Grants H S (.const _) (.const _)
  single := fun _ _ _ _ _ d e m n => q0.1.1 _ m _ n (d.2 _ n e.1) (e.2 _ m d.1)

theorem satisfies (h : Alphabet (q0.skolem H S) H.omega d) : Meets V c d S := by
  intro Q e x m y n
  rintro ⟨z,b,k⟩
  obtain ⟨i,r⟩ := List.mem_iff_get.mp e
  subst Q
  let u := H.num i.val
  have f : Def V {id} (fun z => Ask H 0 S u x y z) := by kp_form
  obtain ⟨v,v0,j,t⟩ := q0.1.minimal H.kp f ⟨z,⟨b,q0.2 _ b⟩,(ask_exact H i).mpr k⟩
  have g : Grants H S c l u x y v := ⟨j,fun _ r => t _ ⟨r,q0.2 _ r⟩⟩
  exact ⟨v,h.call (h.ord _ (H.num_mem _)) m n v0.1 g,(ask_exact H i).mp j⟩

end Listed

theorem Core.small_hull (H : Core V) [Nonempty U] (l : Constructible Truth.checks V)
    (s : Sub V H.omega c) (S : List (Request V)) :
    ∃d f, Sub V d c ∧ Sub V H.omega d ∧ Injection V d H.omega f ∧ Meets V c d S := by
  obtain ⟨T⟩ := H.kp.numeric_packing H.least
  obtain ⟨r,k⟩ := H.kp.listed l c
  obtain ⟨h,q⟩ := (k.skolem H S).tree H T
  obtain ⟨d,e⟩ := H.kp.range_of H.omega c h
  have b := q.alphabet H.kp s e
  obtain ⟨Y⟩ := q.label e (z:=d) (fun _ x => x)
  obtain ⟨f,w⟩ := Y.pin H.kp H.ord
  exact ⟨d,f,b.sub,b.ord,w,k.satisfies H S b⟩

#print axioms Core.small_hull
end
end GapStudy.Separation
