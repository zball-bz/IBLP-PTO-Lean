import ThreeSort.Outputs
import OneYTruth.ACA.SecondComplete

/-! A tagged one-domain coding in the published finitary calculus.
Tags 0, 1, 2 name the three domains. Symbols 3 and 4 are membership.
The numerical relation at source index i is target symbol 5+i.
Overlapping tag sets cause no difficulty because the source sorts are
separate and every object quantifier is relativized. -/
namespace GapStudy.ThreeSort.Tagged
open OneY.PairPTO.ACA.Second Formula Function

variable {U : Type} {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
  {σ : ℕ → U} {ζ : ℕ → U → Prop}

def tag (k i : ℕ) : Formula := .rel k i i
def dom (W : ℕ → U → U → Prop) (k : ℕ) := {x // W k x x}

def KindIndex : Kind → ℕ
  | .num => 0
  | .real => 1

def extAx (k : ℕ) : Formula :=
  .imp (tag (k+1) 0) (.imp (tag (k+1) 1) (.imp
    (.all 2 (.imp (tag k 2)
      (.and (.imp (.rel (3+k) 2 0) (.rel (3+k) 2 1))
        (.imp (.rel (3+k) 2 1) (.rel (3+k) 2 0))))) (.eq 0 1)))

inductive Shape : Formula → Prop
  | existN : Shape (.ex 0 (tag 0 0))
  | existR : Shape (.ex 0 (tag 1 0))
  | existF : Shape (.ex 0 (tag 2 0))
  | extR : Shape (extAx 0)
  | extF : Shape (extAx 1)

def Ext (W : ℕ → U → U → Prop) (k : ℕ) :=
  ∀ x y : dom W (k+1), (∀ z : dom W k, W (3+k) z.val x.val ↔ W (3+k) z.val y.val) → x = y

structure Sorted (W : ℕ → U → U → Prop) : Prop where
  N : Nonempty (dom W 0)
  R : Nonempty (dom W 1)
  F : Nonempty (dom W 2)
  extR : Ext W 0
  extF : Ext W 1

theorem ext_real (k : ℕ) : (extAx k).Real W D σ ζ ↔
    (W (k+1) (σ 0) (σ 0) → W (k+1) (σ 1) (σ 1) →
      (∀ z : dom W k, W (3+k) z.val (σ 0) ↔ W (3+k) z.val (σ 1)) → σ 0 = σ 1) := by
  simp (disch:=decide) only [extAx,tag,real_imp,real_all,Real,
    update_of_ne,update_self,dom,Subtype.forall]
  simp only [iff_iff_implies_and_implies]

theorem exist_iff [Nonempty U] (ne : ∃ A, D A) (k : ℕ) :
    Valid W D (.ex 0 (tag k 0)) ↔ Nonempty (dom W k) := by
  obtain ⟨A,h⟩ := ne
  obtain ⟨u⟩ := ‹Nonempty U›
  constructor
  · intro v
    obtain ⟨x,m⟩ := v (fun _ => u) (fun _ => A) (fun _ => h)
    simp only [tag,Real,update_self] at m
    exact ⟨⟨x,m⟩⟩
  rintro ⟨⟨x,m⟩⟩ ρ _ _
  exact ⟨x,by simp [tag,Real,m]⟩

theorem ext_iff (ne : ∃ A, D A) (k : ℕ) :
    Valid W D (extAx k) ↔ Ext W k := by
  constructor
  · intro v x y h
    obtain ⟨A,m⟩ := ne
    let σ := update (fun _ : ℕ => x.val) 1 y.val
    have e := (ext_real k).mp (v σ (fun _ => A) (fun _ => m))
    simp only [σ,update_of_ne (by decide : (0:ℕ) ≠ 1),update_self] at e
    exact Subtype.ext (e x.property y.property h)
  intro e ρ _ _
  exact (ext_real k).mpr fun a b t =>
    congrArg Subtype.val (e ⟨ρ 0,a⟩ ⟨ρ 1,b⟩ t)

theorem shape_iff [Nonempty U] (ne : ∃ A, D A) :
    (∀ p, Shape p → Valid W D p) ↔ Sorted W := by
  constructor
  · intro h
    exact ⟨(exist_iff ne _).mp (h _ .existN),(exist_iff ne _).mp (h _ .existR),
      (exist_iff ne _).mp (h _ .existF),(ext_iff ne _).mp (h _ .extR),
      (ext_iff ne _).mp (h _ .extF)⟩
  intro h p a
  cases a with
  | existN => exact (exist_iff ne _).mpr h.N
  | existR => exact (exist_iff ne _).mpr h.R
  | existF => exact (exist_iff ne _).mpr h.F
  | extR => exact (ext_iff ne _).mpr h.extR
  | extF => exact (ext_iff ne _).mpr h.extF

def model (h : Sorted W) : Model where
  N := dom W 0
  R := dom W 1
  F := dom W 2
  num := h.N
  real := h.R
  fam := h.F
  pred i x y := W (5+i) x.val y.val
  lower x r := W 3 x.val r.val
  upper r c := W 4 r.val c.val
  real_ext := fun {x y} => h.extR x y
  fam_ext := fun {x y} => h.extF x y

/-- The context names ambient first-order variables. `fresh t`
frees every slot below t+2, including the two comprehension slots. -/
structure Slots where
  n : ℕ → ℕ
  r : ℕ → ℕ
  f : ℕ → ℕ

namespace Slots

def push (s : Slots) : Kind → ℕ → Slots
  | .num, i => {s with n := cons s.n i}
  | .real, i => {s with r := cons s.r i}

def top (s : Slots) (i : ℕ) : Slots := {s with f := cons s.f i}

def fresh (s : Slots) (d : ℕ) :=
  ∀ i, d+2 ≤ s.n i ∧ d+2 ≤ s.r i ∧ d+2 ≤ s.f i

def agrees (s : Slots) (h : Sorted W) (σ : ℕ → U) (ρ : Env (model h)) (m : ℕ) :=
  ∀ i, i < m → σ (s.n i) = (ρ.n i).val ∧ σ (s.r i) = (ρ.r i).val ∧ σ (s.f i) = (ρ.f i).val

variable {s : Slots} {h : Sorted W} {ρ : Env (model h)} {d m a b : ℕ}

theorem fresh.weaken (l : s.fresh d) (p : a ≤ d) : s.fresh a := by
  intro i
  have := l i
  omega

theorem agrees.weaken (l : s.agrees h σ ρ m) (p : a ≤ m) : s.agrees h σ ρ a :=
  fun i v => l i (Nat.lt_of_lt_of_le v p)

theorem agrees.change (l : s.agrees h σ ρ m) (p : s.fresh d) (w : a < d+2) (x : U) :
    s.agrees h (update σ a x) ρ m := by
  intro i e
  have := p i
  simp only [update_of_ne (by omega : s.n i ≠ a),update_of_ne (by omega : s.r i ≠ a),
    update_of_ne (by omega : s.f i ≠ a)]
  exact l i e

theorem fresh.push (l : s.fresh (d+1)) (k : Kind) : (s.push k (d+2)).fresh d := by
  intro i
  cases k <;> cases i with
  | zero => have := l 0; simp only [Slots.push,cons]; omega
  | succ j => have := l j; have := l (j+1); simp only [Slots.push,cons]; omega

theorem fresh.top (l : s.fresh (d+1)) : (s.top (d+2)).fresh d := by
  intro i
  cases i with
  | zero => have := l 0; simp only [Slots.top,cons]; omega
  | succ j => have := l j; have := l (j+1); simp only [Slots.top,cons]; omega

theorem agrees.upN {x : dom W 0} (l : s.agrees h σ ρ m) (u : σ a = x.val) :
    (s.push .num a).agrees h σ (ρ.bind .num x) m := by
  rintro (_|i) p
  · exact ⟨u,(l 0 p).2⟩
  exact ⟨(l i (by omega)).1,(l (i+1) p).2⟩

theorem agrees.upR {x : dom W 1} (l : s.agrees h σ ρ m) (u : σ a = x.val) :
    (s.push .real a).agrees h σ (ρ.bind .real x) m := by
  rintro (_|i) p
  · exact ⟨(l 0 p).1,u,(l 0 p).2.2⟩
  exact ⟨(l (i+1) p).1,(l i (by omega)).2.1,(l (i+1) p).2.2⟩

theorem agrees.upF {x : dom W 2} (l : s.agrees h σ ρ m) (u : σ a = x.val) :
    (s.top a).agrees h σ (ρ.top x) m := by
  rintro (_|i) p
  · exact ⟨(l 0 p).1,(l 0 p).2.1,u⟩
  exact ⟨(l (i+1) p).1,(l (i+1) p).2.1,(l i (by omega)).2.2⟩

end Slots
#print axioms shape_iff
end GapStudy.ThreeSort.Tagged
