import Stamps.Birth

/-! A mask lists positions for the positive gates. Fields above a
gate's own depth may be discarded while its challenge is replayed. -/
namespace GapStudy.Refutation.Lineage
variable {T : Lineage} {a b c z : T.A} {i j d : ℕ}
namespace Mask

def Match (n : ℕ) (t u : T.Mask a) := ∀ i, i<n → t i=u i

structure Slot (t : T.Mask a) (x : T.Env a) (i : ℕ)
    (e : T.Here z a) (s : T.Mask z) (u : T.Env z) : Prop where
  here : t i = some ⟨z,e⟩
  earlier : Match i t ((inc e).mask s)
  input : x = (inc e).env u

def OK (d : ℕ) (t : T.Mask a) (x : T.Env a) :=
  ∀ i, i ≤ d → ∃ z, ∃ e : T.Here z a, ∃ s u, Slot t x i e s u

variable {t u v : T.Mask a} {x : T.Env a} {e : T.Here z a}
   {s : T.Mask z} {y : T.Env z}

theorem Match.refl (n : ℕ) (t : T.Mask a) : Match n t t := fun _ _ => rfl

theorem Match.symm (h : Match d t u) : Match d u t :=
  fun i b => (h i b).symm

theorem Match.trans (h : Match d t u) (k : Match d u v) : Match d t v :=
  fun i b => (h i b).trans (k i b)

theorem Match.restrict (h : Match d t u) (l : i ≤ d) : Match i t u :=
  fun j b => h j (b.trans_le l)

theorem Match.move (h : Match d t u) (f : T.Change a b) : Match d (f.mask t) (f.mask u) := by
  intro i b
  rw [Change.mask,Change.mask,h i b]

theorem Slot.adjust (h : Slot t x i e s y) (m : Match (i+1) u t) :
    Slot u x i e s y :=
  ⟨(m i (Nat.lt_succ_self _)).trans h.here,(m.restrict (Nat.le_succ i)).trans h.earlier,h.input⟩

theorem Slot.move (h : Slot t x i e s y) (f : T.Change a b) :
    Slot (f.mask t) (f.env x) i (f.prior e)
      ((f.sub (ahead e)).mask s) ((f.sub (ahead e)).env y) := by
  constructor
  · rw [Change.mask,h.here]
    rfl
  · rw [← Change.mask_comp,← Change.inc,Change.mask_comp]
    exact h.earlier.move f
  rw [h.input,← Change.env_comp,Change.inc,Change.env_comp]

theorem Slot.congr (h : Slot t x i e s y) {u : T.Mask z}
    (v : Match i s u) : Slot t x i e u y :=
  ⟨h.here,h.earlier.trans (v.move _),h.input⟩

theorem OK.move (h : OK d t x) (f : T.Change a b) : OK d (f.mask t) (f.env x) := by
  intro i v
  obtain ⟨z,e,s,u,c⟩ := h i v
  exact ⟨_,_,_,_,c.move f⟩

theorem OK.drop (h : OK d t x) (l : i ≤ d) : OK i t x := fun j b => h j (b.trans l)

theorem OK.number (h : OK d t x) (l : ℕ) : OK d t (x.number l) := by
  intro i v
  obtain ⟨z,e,s,u,c⟩ := h i v
  exact ⟨z,e,s,u.number l,c.here,c.earlier,by rw [c.input,Change.number]⟩

theorem OK.real (h : OK d t x) (l : T.Real a) : OK d t (x.real l) := by
  intro i v
  obtain ⟨z,e,s,u,c⟩ := h i v
  exact ⟨z,e,s,u.real (withdraw e l),c.here,c.earlier,
    by rw [c.input,Change.real,inc_out]⟩

open Function

def extend (d : ℕ) (t : T.Mask a) (g : T.Here a b) : T.Mask b :=
  update ((inc g).mask t) d (some ⟨a,g⟩)

theorem added (d : ℕ) (t : T.Mask a) (g : T.Here a b) (x : T.Env a) :
    Slot (extend d t g) ((inc g).env x) d g t x :=
  ⟨update_self _ _ _,fun _ b => update_of_ne b.ne _ _,rfl⟩

theorem begin (g : T.Here a b) (x : T.Env a) :
    OK 0 (extend 0 (fun _ => none) g) ((inc g).env x) := by
  intro i v
  obtain rfl := Nat.eq_zero_of_le_zero v
  exact ⟨_,_,_,_,added _ _ _ _⟩

theorem OK.next (h : OK d t x) (g : T.Here a b) :
    OK (d+1) (extend (d+1) t g) ((inc g).env x) := by
  intro i v
  rcases v.eq_or_lt with rfl|l
  · exact ⟨_,_,_,_,added _ _ _ _⟩
  obtain ⟨_,_,_,_,c⟩ := h.move (inc g) i (Nat.le_of_lt_succ l)
  exact ⟨_,_,_,_,c.adjust (fun j k => update_of_ne (show j≠d+1 by omega) _ _)⟩

end Mask
end GapStudy.Refutation.Lineage
