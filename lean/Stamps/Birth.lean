import Stamps.Labels

namespace GapStudy.Refutation.Lineage
variable {T : Lineage} {a b c z y : T.A} {i j : Bool}

def inc (e : T.Here a b) : T.Change a b where
  act := id
  prior := fun _ _ h => below_here h e
  inside := fun _ _ _ _ h => h

theorem old_to_here {t : Label T} (e : T.Here a b) (h : t.live false b) :
    t.live false a := by
  cases t
  · trivial
  exact ⟨T.previous e h.1,h.2⟩

def withdraw (e : T.Here a b) (x : T.Real b) : T.Real a :=
  ⟨x.val,old_to_here e x.property⟩

@[simp] theorem inc_name (e : T.Here a b) (x : T.Name i a) :
    ((inc e).name x).val=x.val := Label.id x.val

@[simp] theorem inc_out (e : T.Here a b) (x : T.Real b) :
    (inc e).name (withdraw e x) = x := Subtype.ext (inc_name _ _)

def named (e : T.prior i z a) (k : ℕ) (p : Body) (d : T.Env z) : T.Name i a :=
  ⟨.born z k p d.n (fun l => (d.r l).val) (fun l => (d.c l).val),
    e,fun l => (d.r l).property,fun l => (d.c l).property⟩

@[simp] theorem not_nil (e : T.prior i z a) (k : ℕ) (p : Body) (d : T.Env z) :
    named e k p d ≠ nil a i := by
  intro h
  have := congrArg Subtype.val h
  contradiction

theorem built {e : T.prior i z a} {u : T.prior i y a}
    {k l : ℕ} {p q : Body} {d : T.Env z} {t : T.Env y}
    (h : named e k p d = named u l q t) :
    k=l ∧ p=q ∧ ∃ v : z=y, v ▸ d = t := by
  obtain ⟨rfl,rfl,rfl,n,r,f⟩ := Label.born.inj (congrArg Subtype.val h)
  refine ⟨rfl,rfl,rfl,Change.env_ext (fun i => congrFun n _) ?_ ?_⟩
  · exact fun i => Subtype.ext (congrFun r i)
  exact fun i => Subtype.ext (congrFun f i)

@[simp] theorem Change.named (f : T.Change a b) (e : T.prior i z a)
    (k : ℕ) (p : Body) (d : T.Env z) :
    f.name (Lineage.named e k p d) =
      Lineage.named (f.prior e) k p ((f.sub (ahead e)).env d) := rfl

theorem Change.inc (f : T.Change a b) (e : T.Here z a) :
    (Lineage.inc e).thenDo f = (f.sub (ahead e)).thenDo (Lineage.inc (f.prior e)) :=
  Change.ext _ rfl

theorem local_then (e : T.Here a b) (t : T.Here b c) :
    (inc e).thenDo (inc t) = inc (T.trans e t) := Change.ext _ rfl

def Mask (T : Lineage) (a : T.A) := ℕ → Option {i // T.Here i a}

namespace Change
variable (f : T.Change a b)
def place (x : {i // T.Here i a}) : {j // T.Here j b} := ⟨f.act x.val,f.prior x.property⟩

def mask (x : T.Mask a) : T.Mask b := fun i => (x i).map f.place

@[simp] theorem place_id (x : {i // T.Here i a}) : (ident a).place x = x := rfl
@[simp] theorem place_comp (g : T.Change b c) (x : {i // T.Here i a}) :
    (f.thenDo g).place x = g.place (f.place x) := rfl

@[simp] theorem mask_id (x : T.Mask a) : (ident a).mask x = x := by
  funext i
  rw [mask]
  cases x i <;> rfl

@[simp] theorem mask_comp (g : T.Change b c) (x : T.Mask a) :
    (f.thenDo g).mask x = g.mask (f.mask x) := by
  funext i
  simp only [mask]
  cases x i <;> rfl

theorem mask_eq {g : T.Change a b} (e : f.agrees g) (x : T.Mask a) :
    f.mask x = g.mask x := by
  funext i
  have d : @place T a b f = g.place :=
    funext fun p => Subtype.ext (e _ (ahead p.property))
  rw [mask,mask,d]

theorem over (f : T.Change a b) (v : T.Env a) (k : ℕ) (c : ℕ → T.Fam a) :
    f.env (v.over k c) = (f.env v).over k (f.name ∘ c) := Vec.map_over _ _ _ _ _ _

end Change

end GapStudy.Refutation.Lineage
