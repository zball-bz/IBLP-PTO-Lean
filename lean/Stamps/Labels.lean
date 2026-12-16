import Stamps.Lineage

/-! Labels include the exact defining block and all old parameters.
Subterms of a name live at the earlier mark, never at the consumer.
The dummy family and the external real are the two empty labels. -/
namespace GapStudy.Refutation.Lineage
open ThreeSort
variable {T : Lineage} {a b c z : T.A} {i j : Bool}

inductive Label (T : Lineage) where
  | blank
  | born (z : T.A) (k : ℕ) (p : Body) (n : ℕ → ℕ) (r f : ℕ → Label T)

namespace Label

def live (i : Bool) (a : T.A) : Label T → Prop
  | .blank => True
  | .born z _ _ _ r f => T.prior i z a ∧ (∀ l, (r l).live false z) ∧ ∀ l, (f l).live true z

def change (h : T.A → T.A) : Label T → Label T
  | .blank => .blank
  | .born z k p n r f => .born (h z) k p n (fun l => (r l).change h) (fun l => (f l).change h)

theorem id (x : Label T) : x.change _root_.id = x := by
  induction x with
  | blank => rfl
  | born z k p n r f ir jf =>
    rw [change,funext ir,funext jf];rfl

theorem comp (x : Label T) (f g : T.A → T.A) :
    x.change (g ∘ f) = (x.change f).change g := by
  induction x with
  | blank => rfl
  | born z k p n r h ir jh =>
    rw [change,change,change,funext ir,funext jh];rfl

theorem valid {x : Label T} (f : T.Change a b) (h : x.live i a) :
    (x.change f.act).live i b := by
  induction x generalizing a b i with
  | blank => trivial
  | born z k p n r g u v =>
    let j := f.sub (ahead h.1)
    exact ⟨f.prior h.1,fun l => u l j (h.2.1 l),fun l => v l j (h.2.2 l)⟩

theorem congr {x : Label T} (h : x.live i a) {f g : T.A → T.A}
    (e : ∀ y, T.Prev y a → f y = g y) : x.change f = x.change g := by
  induction x generalizing a i with
  | blank => rfl
  | born z k p n r q u v =>
    have m := ahead h.1
    have b (y) (p : T.Prev y z) := e y (p.trans m)
    have d := fun l => u l (h.2.1 l) b
    have t := fun l => v l (h.2.2 l) b
    rw [change,change,e _ m,funext d,funext t]

theorem at_old {x : Label T} (e : T.Old a b) (h : x.live i a) :
    x.live false b := by
  cases x with
  | blank => trivial
  | born z k p n r f => exact ⟨below_old h.1 e,h.2⟩

theorem at_here {x : Label T} (e : T.Here a b) (h : x.live i a) :
    x.live i b := by
  cases x with
  | blank => trivial
  | born z k p n r f => exact ⟨below_here h.1 e,h.2⟩

end Label

abbrev Name (T : Lineage) (i : Bool) (a : T.A) := {x : Label T // x.live i a}
abbrev Real (T : Lineage) := T.Name false
abbrev Fam (T : Lineage) := T.Name true
abbrev Env (T : Lineage) (a : T.A) := Vec ℕ (T.Real a) (T.Fam a)

def nil (a : T.A) (i : Bool) : T.Name i a := ⟨.blank,trivial⟩

namespace Change
variable (f : T.Change a b)

def name (x : T.Name i a) : T.Name i b := ⟨x.val.change f.act,Label.valid f x.property⟩
def env (d : T.Env a) : T.Env b := d.map _root_.id f.name f.name

@[simp] theorem blank (j : Bool) : f.name (nil a j) = nil b j := rfl

@[simp] theorem name_id (x : T.Name i a) : (ident a).name x = x := Subtype.ext (Label.id _)

@[simp] theorem name_comp (g : T.Change b c) (x : T.Name i a) :
    (f.thenDo g).name x = g.name (f.name x) := Subtype.ext (Label.comp x.val f.act g.act)

theorem name_eq {g : T.Change a b} (h : f.agrees g) (x : T.Name i a) : f.name x = g.name x :=
  Subtype.ext (Label.congr x.property h)

@[simp] theorem env_n (d : T.Env a) (l) : (f.env d).n l = d.n l := rfl
@[simp] theorem env_r (d : T.Env a) (l) : (f.env d).r l = f.name (d.r l) := rfl
@[simp] theorem env_c (d : T.Env a) (l) : (f.env d).c l = f.name (d.c l) := rfl

theorem env_ext {a : T.A} {d e : T.Env a} (n : ∀ l, d.n l = e.n l)
    (r : ∀ l, d.r l = e.r l) (c : ∀ l, d.c l = e.c l) : d=e := by
  cases d; cases e
  have u := funext n
  have v := funext r
  have w := funext c
  simp only at u v w
  rw [u,v,w]

@[simp] theorem env_id (d : T.Env a) : (ident a).env d = d :=
  env_ext (fun _ => rfl) (fun _ => name_id _) (fun _ => name_id _)

@[simp] theorem env_comp (g : T.Change b c) (d : T.Env a) :
    (f.thenDo g).env d = g.env (f.env d) :=
  env_ext (fun _ => rfl) (fun _ => name_comp _ _ _) (fun _ => name_comp _ _ _)

theorem env_eq {g : T.Change a b} (h : f.agrees g) (d : T.Env a) :
    f.env d = g.env d :=
  env_ext (fun _ => rfl) (fun _ => name_eq _ h _) (fun _ => name_eq _ h _)

@[simp] theorem number (x : ℕ) (d : T.Env a) : f.env (d.number x) = (f.env d).number x := rfl

@[simp] theorem real (x : T.Real a) (d : T.Env a) :
    f.env (d.real x) = (f.env d).real (f.name x) := by
  simp [env,Vec.map,Vec.real]

end Change
end GapStudy.Refutation.Lineage
