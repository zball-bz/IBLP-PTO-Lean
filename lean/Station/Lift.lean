import Station.Vector

/-! Extension of old maps across inserted whole stations. -/
namespace GapStudy.Station
open YNext.Tower (Warp)
variable {m n i j k l s t u v w x y z : ℕ} {f g h : Fn} {a b c : Warp}

def limitFn (i j : ℕ) (f : Fn) (x : ℕ) := if x < i then f x else j+(x-i)
theorem limit_low (e : x < i) : limitFn i j f x=f x := if_pos e
theorem limit_high (e : i≤x) : limitFn i j f x=j+(x-i) := if_neg e.not_gt
@[simp] theorem limit_now (i j : ℕ) (f : Fn) : limitFn i j f i = j := by simp [limitFn]

theorem Increasing.extend (p : Increasing i j f) : StrictMono (limitFn i j f) := by
  intro u v e
  rcases lt_or_ge v i with t|t
  · rw [limit_low (e.trans t),limit_low t];exact p.lt e t.le
  rw [limit_high t]
  rcases lt_or_ge u i with l|l
  · rw [limit_low l]
    exact (p.early l).trans_le (Nat.le_add_right ..)
  rw [limit_high l];omega

theorem Increasing.agree (p : Increasing i j f) : Agree i (limitFn i j f) f := by
  intro x l
  rcases l.eq_or_lt with rfl|t
  · exact (limit_now _ _ _).trans p.last.symm
  exact limit_low t

def slack (a : Warp) (f : Fn) (b : Warp) (i : ℕ) :=
  ∀ z, z < i → a.inc z ≤ b.inc (f z)

def grow (a : Warp) (b : Warp) (f : Fn) := a.restore (b ∘ f)

theorem grow_at (w : v ≤ a.inc u) : grow a b f (a u+v)=b (f u)+v := a.read w

@[simp] theorem grow_base (a b : Warp) (f : Fn) (i) :
    grow a b f (a i)=b (f i) := a.original _ _

theorem grow_agree (a b : Warp) (e : Agree i f g) : Agree (a i) (grow a b f) (grow a b g) := by
  intro x l
  rcases l.eq_or_lt with rfl|l
  · rw [grow_base,grow_base,e _ le_rfl]
  obtain ⟨u,v,t,h,rfl⟩ := a.locate l
  rw [grow_at h,grow_at h,e _ t.le]

theorem growth (z : v ≤ a.inc u) (p : u < i) : a u+v<a i := by
  have l := a.mon (show u+1 ≤ i from p)
  rw [a.step] at l
  omega

theorem enlarge (l : x<y) (e : k ≤ b.inc x) : b x+k<b y := growth e l

theorem grow_inside (p : Increasing i j f) (w : slack a f b i) (h : x < i)
    (e : y≤a.inc x) : b (f x)+y<b j :=
  enlarge (p.early h) (e.trans (w x h))

theorem increasing_of_steps (e : f i=j) (h : ∀ x, x < i → f x < f (x+1)) : Increasing i j f := by
  refine ⟨e,?_⟩
  intro u v p d
  induction p with
  | refl => exact h _ d
  | @step j b ih => exact (ih (by omega)).trans (h _ d)

theorem grow_inc (p : Increasing i j f) (w : slack a f b i) :
    Increasing (a i) (b j) (grow a b f) := by
  apply increasing_of_steps (by rw [grow_base,p.last])
  intro x l
  obtain ⟨u,v,t,h,rfl⟩ := a.locate l
  rw [grow_at h]
  rcases h.eq_or_lt with rfl|h
  · rw [← a.step,grow_base]
    exact enlarge (p.lt (Nat.lt_succ_self u) t) (w _ t)
  rw [Nat.add_assoc,grow_at (show v+1≤a.inc u from h)]
  omega

theorem grow_comp (h : slack a f b i) :
    Agree (a i) (grow a c (g ∘ f)) (grow b c g ∘ grow a b f) := by
  intro z hz
  rcases hz.eq_or_lt with rfl|hz
  · rw [Function.comp_apply,grow_base,grow_base,grow_base]
    rfl
  obtain ⟨u,v,t,l,rfl⟩ := a.locate hz
  rw [Function.comp_apply,grow_at l,grow_at l,grow_at (l.trans (h u t))]
  rfl

theorem grow_early (h : ∀ u, u < i → f u=u) (l : x<a i) : grow a a f x=x := by
  obtain ⟨u,v,t,z,rfl⟩ := a.locate l
  rw [grow_at z,h _ t]

def plain : Warp := ⟨id,rfl,strictMono_id⟩
@[simp] theorem plain_apply (i) : plain i=i := rfl
@[simp] theorem plain_inc (i) : plain.inc i=0 := by rw [Warp.inc,plain_apply,plain_apply];omega

@[simp] theorem grow_plain (a : Warp) (f : Fn) (x) : grow plain a f x=a (f x) :=
  grow_base _ _ _ _

theorem full_inc (a b : Warp) (l : a.inc i = b.inc (f i)) (e : f i=j)
    (v : x ≤ a.inc i) :
    grow a b f (a i+x) = b j+x ∧
    (∀ r, r≤x → grow a b f (a i+r) = b j+r) ∧ x≤b.inc j :=
  ⟨by rw [grow_at v,e],fun _ p => by rw [grow_at (p.trans v),e],by rwa [←e,←l]⟩

#print axioms grow_comp
end GapStudy.Station
