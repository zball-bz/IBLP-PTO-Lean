import Stamps.Packet

/-! A restriction of a caller has identity action on the earlier
part of its path. An apparent birth record can then be read back
there, including its parameters. -/
namespace GapStudy.Refutation.Lineage
variable {T : Lineage} {a b c z : T.A} {i : Bool}

def Plain (f : T.Change a b) := f.act = id
namespace Plain
variable {f : T.Change a b}

theorem label (h : Plain f) (x : T.Name i a) : (f.name x).val = x.val := by
  change x.val.change f.act = _
  rw [h,Label.id]

theorem root (h : Plain f) {y : T.Name i a} {e : T.prior i z b} {k : ℕ} {p : Body}
    {x : T.Env z} (l : f.name y = named e k p x) :
    ∃ d : T.prior i z a, y = named d k p x := by
  have u := (h.label y).symm.trans (congrArg Subtype.val l)
  have b := y.property
  rw [u] at b
  exact ⟨b.1,Subtype.ext u⟩

theorem place (h : Plain f) (x : {i // T.Here i a}) : (f.place x).val = x.val :=
  congrFun h x.val

theorem mask (h : Plain f) {t : T.Mask a} (n : ℕ) :
    ((f.mask t) n).map Subtype.val = (t n).map Subtype.val := by
  rw [Change.mask,Option.map_map]
  exact congrArg (fun g => (t n).map g) (funext h.place)

theorem incidence (h : Plain f) (e : T.Here z b) (d : T.Here z a) :
    (inc d).thenDo f = inc e := Change.ext _ (by change f.act ∘ id = id;rw [h];rfl)

theorem family (h : Plain f) {x : T.Real a} {u : T.Real z} (e : T.Here z b)
    (d : T.Here z a) (q : f.name x = (inc e).name u) : x = (inc d).name u := by
  apply Subtype.ext
  rw [← h.label x,q,inc_name,inc_name]

theorem slot (h : Plain f) {t : T.Mask a} {s : T.Mask z} {x : T.Env a}
    {r : T.Env z} {e : T.Here z b} {d : ℕ}
    (l : Mask.Slot (f.mask t) (f.env x) d e s r) :
    ∃ p : T.Here z a, Mask.Slot t x d p s r := by
  have u := h.mask (t:=t) d
  rw [l.here,Option.map_some] at u
  obtain ⟨y,v⟩ := Option.map_eq_some_iff.mp u.symm
  obtain ⟨q,rfl⟩ := v
  refine ⟨y.property,q,?_,?_⟩
  · intro j v
    have z := (h.mask (t:=t) j).symm
    rw [l.earlier j v] at z
    have a' := h.mask (t:=(inc y.property).mask s) j
    rw [← Change.mask_comp,h.incidence e y.property] at a'
    exact Option.map_injective Subtype.val_injective (z.trans a')
  have t := l.input
  rw [← h.incidence e y.property,Change.env_comp] at t
  refine Change.env_ext ?_ ?_ ?_
  · exact fun j => congrArg (fun d => d.n j) t
  · intro j
    apply Subtype.ext
    rw [← h.label (x.r j),← Change.env_r,t,Change.env_r,h.label]
  intro j
  apply Subtype.ext
  rw [← h.label (x.c j),← Change.env_c,t,Change.env_c,h.label]

end Plain
end GapStudy.Refutation.Lineage
