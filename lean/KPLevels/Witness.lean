import KPLevels.Frames

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open OneY.PairPTO.ACA.Second.Formula Parse

def witnessRequest [Nonempty U] (V : Relation U) (c : U) (i : ℕ) (q : Formula) :
    Request V where
  accepts p _ z := Unpack V c q i z (width q) p (fun _ => z)
  check := fun u _ w => check_unpack c q i _ w u (σ:=fun _ => _) (fun _ => w)

theorem val_update (σ : ℕ → Inside V c) (i : ℕ) (z : Inside V c) :
    (fun j => (update σ i z j).val) = update (fun j => (σ j).val) i z.val := by
  funext j
  by_cases h : j=i
  · subst j;simp
  simp only [update_of_ne h]

theorem request_iff [Nonempty U] (i : ℕ) {q : Formula} (m : Matrix false q)
    (σ : ℕ → Inside V c) (h : Packed V c (fun i => (σ i).val) (width q) p) (z : Inside V c) :
    (witnessRequest V c i q).accepts p p z.val ↔
      EdgeCode.Sat (inner V c) q (update σ i z) := by
  let τ : ℕ → Inside V c := fun j => if j<width q then σ j else z
  have e : (fun j => (τ j).val) = fun j => if j<width q then (σ j).val else z.val := by
    funext j;unfold τ;split <;> rfl
  have t := in_frame q m (update τ i z)
  rw [val_update,e] at t
  refine (h.unpack q i z.val (fun _ => z.val)).trans (t.trans ?_)
  apply (Ren.identity q).transfer _ (fun _ _ => rfl)
  intro j w
  by_cases n : j=i
  · subst j;simp
  simp only [id_eq,update_of_ne n,τ,if_pos (BoundedDef.free_lt w)]

theorem Elementary.pick [Nonempty U] (e : Elementary V c d) {i : ℕ} {q : Formula}
    (m : Matrix false q) (r : CoversRequest V c d (witnessRequest V c i q))
    (σ : ℕ → Inside V c) (k : ∀j, Mem V (σ j).val d)
    (u : ∃x, EdgeCode.Sat (inner V c) q (update σ i x)) :
    ∃x : Inside V c, Mem V x.val d ∧ EdgeCode.Sat (inner V c) q (update σ i x) := by
  obtain ⟨p,j,h⟩ := e.pack (fun j => (σ j).val) k (width q)
  obtain ⟨x,t⟩ := u
  obtain ⟨y,n,v⟩ := r _ j _ j ⟨_,x.property,(request_iff i m σ h x).mpr t⟩
  exact ⟨⟨y,e.sub _ n⟩,n,(request_iff i m σ h ⟨y,e.sub _ n⟩).mp v⟩

def embed (e : Elementary V c d) (σ : ℕ → Inside V d) : ℕ → Inside V c :=
  fun j => ⟨(σ j).val,e.sub _ (σ j).property⟩

theorem embed_update (e : Elementary V c d) (σ : ℕ → Inside V d) (i : ℕ)
    (x : Inside V c) (h : Mem V x.val d) :
    embed e (update σ i ⟨x.val,h⟩)=update (embed e σ) i x := by
  funext j
  by_cases r : j=i
  · subst j;simp [embed]
  simp only [embed,update_of_ne r]

def Reflects (V : Relation U) (c : U) (q : Formula) (S : List (Request V)) :=
  ∀ d, ∀ e : Elementary V c d, Meets V c d S → ∀ σ : ℕ → Inside V d,
    (EdgeCode.Sat (inner V c) q (embed e σ) ↔ EdgeCode.Sat (inner V d) q σ)

theorem reflect_exists [Nonempty U] {q : Formula} {S : List (Request V)} (i : ℕ)
    (m : Matrix false q) (r : Reflects V c q S) :
    Reflects V c (.ex i q) (witnessRequest V c i q :: S) := by
  intro d e h σ
  have k := r _ e (fun _ n => h _ (.tail _ n))
  constructor
  · intro l
    obtain ⟨x,t,p⟩ := e.pick m (h _ (.head _)) (embed e σ) (fun j => (σ j).property) l
    refine ⟨⟨x.val,t⟩,(k _).mp ?_⟩
    rwa [embed_update e σ i x t]
  rintro ⟨x,l⟩
  let y : Inside V c := ⟨x.val,e.sub _ x.property⟩
  refine ⟨y,?_⟩
  have f := (k _).mpr l
  rwa [embed_update e σ i y x.property] at f

#print axioms reflect_exists

theorem reflect_mem (V : Relation U) (c : U) (i j : ℕ) :
    Reflects V c (bel i j) [] := fun _ _ _ _ => Iff.rfl

theorem reflect_and {q p : Formula} {S T : List (Request V)} (u : Reflects V c q S)
    (v : Reflects V c p T) : Reflects V c (.and q p) (S ++ T) :=
  fun d e h σ => and_congr (u _ e (fun _ t => h _ (by simp [t])) σ)
    (v _ e (fun _ t => h _ (by simp [t])) σ)

theorem reflect_list [Nonempty U] (V : Relation U) (c : U) {q : Formula}
    (m : Matrix false q) : ∃ S, Reflects V c q S := by
  induction m with
  | eq i j =>
    refine ⟨[],fun _ e _ σ => ?_⟩
    change (embed e σ i = embed e σ j ↔ σ i = σ j)
    rw [← Subtype.val_inj,← Subtype.val_inj (a:=σ i)]
    rfl
  | mem i j => exact ⟨_,reflect_mem V c i j⟩
  | neg _ ih =>
    obtain ⟨S,t⟩ := ih
    exact ⟨S,fun _ e h σ => not_congr (t _ e h σ)⟩
  | both _ _ ih jh =>
    obtain ⟨_,p⟩ := ih
    obtain ⟨_,q⟩ := jh
    exact ⟨_,reflect_and p q⟩
  | exists' i _ p ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,reflect_exists i p q⟩
  | bd i j _ p ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,reflect_exists i (.both (.mem i j) p) (reflect_and (reflect_mem V c i j) q)⟩

#print axioms reflect_list
end
end GapStudy.Separation
