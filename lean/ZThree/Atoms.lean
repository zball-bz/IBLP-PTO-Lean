import ZThree.Code

/-! Atomic formulas and transport of the old two-sort definitions. -/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term)
open Function Arithmetic
variable {M : Model} {X : Type} {Γ : Ctx M X} {u v : X → M.N} {r t : X → M.R} {f g : X → M.F}
    {P Q : X → Prop}

theorem Simple.eq (a : Term Γ.num u) (b : Term Γ.num v) : Simple Γ (fun x => u x = v x) := by
  obtain ⟨r⟩ := M.real
  obtain ⟨f⟩ := M.fam
  refine Code.low_iff.mpr ⟨.eq 0 1,fun x =>
    ⟨fun j => if j=0 then u x else v x,fun _ => r,fun _ => f⟩,
    ⟨?_,fun _ => Term.const _,fun _ => Term.const _⟩,fun _ => Iff.rfl⟩
  intro i
  by_cases h : i=0
  · simpa only [h,if_true] using a
  simpa only [if_neg h] using b

theorem Simple.rel (i : ℕ) (a : Term Γ.num u) (b : Term Γ.num v) :
    Simple Γ (fun x => M.pred i (u x) (v x)) := by
  obtain ⟨r⟩ := M.real
  obtain ⟨f⟩ := M.fam
  refine Code.low_iff.mpr ⟨.rel i 0 1,fun x =>
    ⟨fun j => if j=0 then u x else v x,fun _ => r,fun _ => f⟩,
    ⟨?_,fun _ => Term.const _,fun _ => Term.const _⟩,fun _ => Iff.rfl⟩
  intro j
  by_cases h : j=0
  · simpa only [h,if_true] using a
  simpa only [if_neg h] using b

theorem Simple.mem (a : Term Γ.num u) (b : Term Γ.real r) :
    Simple Γ (fun x => M.lower (u x) (r x)) := by
  obtain ⟨f⟩ := M.fam
  exact Code.low_iff.mpr ⟨.mem 0 0,fun x => ⟨fun _ => u x,fun _ => r x,fun _ => f⟩,
    ⟨fun _ => a,fun _ => b,fun _ => Term.const _⟩,fun _ => Iff.rfl⟩

theorem Simple.elem (a : Term Γ.real r) (b : Term Γ.fam f) :
    Simple Γ (fun x => M.upper (r x) (f x)) := by
  obtain ⟨n⟩ := M.num
  exact Code.low_iff.mpr ⟨.elem 0 0,fun x => ⟨fun _ => n,fun _ => r x,fun _ => f x⟩,
    ⟨fun _ => Term.const _,fun _ => a,fun _ => b⟩,fun _ => Iff.rfl⟩

theorem Simple.eqR (a : Term Γ.real r) (b : Term Γ.real t) :
    Simple Γ (fun x => r x = t x) := by
  refine (Local.allN (R:=fun x i => M.lower i (r x) ↔ M.lower i (t x)) ?_).congr
    (fun _ => ⟨M.real_ext,fun e i => by rw [e]⟩)
  intro Y Δ π m u h
  exact (Simple.mem h (m.real a)).iff (Simple.mem h (m.real b))

theorem Simple.eqF (a : Term Γ.fam f) (b : Term Γ.fam g) :
    Simple Γ (fun x => f x = g x) := by
  refine (Local.allR (R:=fun x i => M.upper i (f x) ↔ M.upper i (g x)) ?_).congr
    (fun _ => ⟨M.fam_ext,fun e i => by rw [e]⟩)
  intro Y Δ π m u h
  exact (Simple.elem h (m.fam a)).iff (Simple.elem h (m.fam b))

theorem Simple.top (Γ : Ctx M X) : Simple Γ (fun _ => True) := by
  obtain ⟨n⟩ := M.num
  exact (Simple.eq (Γ:=Γ) (Term.const n) (Term.const n)).congr (fun _ => by simp)

theorem Simple.bot (Γ : Ctx M X) : Simple Γ (fun _ => False) :=
  (Simple.top Γ).neg.congr (fun _ => by simp)

def oldReal (M : Model) (x : M.R) : SetTree.R (Reals M) :=
  ⟨setOfReal M x,x,rfl⟩

theorem oldReal_faithful (M : Model) : Bijective (oldReal M) := by
  constructor
  · intro x y p
    exact M.real_ext fun i => Iff.of_eq (congrFun (congrArg Subtype.val p) i)
  rintro ⟨z,y,rfl⟩
  exact ⟨y,rfl⟩

noncomputable def reals (M : Model) := Equiv.ofBijective _ (oldReal_faithful M)

@[simp] theorem read_old (x : SetTree.R (Reals M)) :
    setOfReal M ((reals M).symm x) = x.val :=
  congrArg Subtype.val ((reals M).apply_symm_apply x)

def Ctx.old (Γ : Ctx M X) : SetTree.Ctx (Reals M) X :=
  ⟨Γ.num,Set.range fun f : Γ.real => oldReal M ∘ f.val⟩

theorem old_term {a : X → SetTree.R (Reals M)} (h : Term Γ.old.real a) :
    Term Γ.real ((reals M).symm ∘ a) := by
  rcases h with ⟨⟨f,t⟩,rfl⟩ | ⟨z,h⟩
  · have e : (reals M).symm ∘ oldReal M ∘ f = f :=
      funext fun x => (reals M).symm_apply_apply (f x)
    exact .inl (e.symm ▸ t : (reals M).symm ∘ oldReal M ∘ f ∈ Γ.real)
  exact .inr ⟨_,fun x => congrArg (reals M).symm (h x)⟩

theorem Simple.of_old {A : SetTree.Arithmetic M.pred (Reals M)} (h : SetTree.Def A Γ.old P) :
    Simple Γ P := by
  obtain ⟨p,n,r,l,b,e⟩ := h
  obtain ⟨a⟩ := M.fam
  let v : X → Env M :=
    fun x => ⟨fun i => n i x,fun i => (reals M).symm (r i x),fun _ => a⟩
  refine Code.low_iff.mpr ⟨embed p id id,v,⟨l,fun i => old_term (b i),fun _ => Term.const _⟩,?_⟩
  intro x
  refine (embed_eval _ _ _ _).trans ?_
  simpa only [v,Function.comp_def,id_eq,read_old] using e x

#print axioms Simple.eqF
#print axioms Simple.of_old
end GapStudy.ThreeSort.Local
