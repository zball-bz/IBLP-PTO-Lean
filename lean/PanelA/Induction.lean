import PanelA.Unique

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section
theorem strong1 {F : ∀ A : World, A.N → A.N → Prop}
    (defn : ∀ {Γ : Context} {a x : Value Γ}, Term Γ a → Term Γ x → 
      Def Γ (fun A z => F A (a A z) (x A z)))
    (A : World) (a : A.N)
    (step : ∀ x, (∀ y, y<x → F A a y) → F A a x) : ∀ x, F A a x := by
  suffices p : ∀ a, (∀ x, (∀ y, y<x → F A a y) → F A a x) → ∀ x, F A a x
    from p a step
  apply Arith.transfer (P:=fun A => ∀ a, (∀ x, (∀ y, y<x → F A a y) → F A a x) → ∀ x, F A a x)
  · repeat' first | arith_step | apply defn
  intro a fstep x
  exact Nat.strongRecOn (motive:=fun z => F genuine a z) x
    (fun y ih => fstep y (fun z l => ih z ((lt_std ..).mp l)))

theorem strong2 {F : ∀ A : World, A.N → A.N → A.N → Prop}
    (defn : ∀ {Γ : Context} {a b x : Value Γ}, Term Γ a → Term Γ b → Term Γ x → 
      Def Γ (fun A z => F A (a A z) (b A z) (x A z)))
    (A : World) (a b : A.N)
    (step : ∀ x, (∀ y, y<x → F A a b y) → F A a b x) : ∀ x, F A a b x := by
  suffices p : ∀ a b, (∀ x, (∀ y, y<x → F A a b y) → F A a b x) → ∀ x, F A a b x
    from p a b step
  apply Arith.transfer (P:=fun A => ∀ a b, (∀ x, (∀ y, y<x → F A a b y) → F A a b x) → ∀ x, F A a b x)
  · repeat' first | arith_step | apply defn
  intro a b fstep x
  exact Nat.strongRecOn (motive:=fun z => F genuine a b z) x
    (fun y ih => fstep y (fun z l => ih z ((lt_std ..).mp l)))

theorem strong3 {F : ∀ A : World, A.N → A.N → A.N → A.N → Prop}
    (defn : ∀ {Γ : Context} {a b c x : Value Γ}, Term Γ a → Term Γ b → Term Γ c → Term Γ x → 
      Def Γ (fun A z => F A (a A z) (b A z) (c A z) (x A z)))
    (A : World) (a b c : A.N)
    (step : ∀ x, (∀ y, y<x → F A a b c y) → F A a b c x) : ∀ x, F A a b c x := by
  suffices p : ∀ a b c, (∀ x, (∀ y, y<x → F A a b c y) → F A a b c x) → ∀ x, F A a b c x
    from p a b c step
  apply Arith.transfer (P:=fun A => ∀ a b c, (∀ x, (∀ y, y<x → F A a b c y) → F A a b c x) → ∀ x, F A a b c x)
  · repeat' first | arith_step | apply defn
  intro a b c fstep x
  exact Nat.strongRecOn (motive:=fun z => F genuine a b c z) x
    (fun y ih => fstep y (fun z l => ih z ((lt_std ..).mp l)))

theorem strong4 {F : ∀ A : World, A.N → A.N → A.N → A.N → A.N → Prop}
    (defn : ∀ {Γ : Context} {a b c d x : Value Γ}, Term Γ a → Term Γ b → Term Γ c → Term Γ d → Term Γ x → 
      Def Γ (fun A z => F A (a A z) (b A z) (c A z) (d A z) (x A z)))
    (A : World) (a b c d : A.N)
    (step : ∀ x, (∀ y, y<x → F A a b c d y) → F A a b c d x) : ∀ x, F A a b c d x := by
  suffices p : ∀ a b c d, (∀ x, (∀ y, y<x → F A a b c d y) → F A a b c d x) → ∀ x, F A a b c d x
    from p a b c d step
  apply Arith.transfer (P:=fun A => ∀ a b c d, (∀ x, (∀ y, y<x → F A a b c d y) → F A a b c d x) → ∀ x, F A a b c d x)
  · repeat' first | arith_step | apply defn
  intro a b c d fstep x
  exact Nat.strongRecOn (motive:=fun z => F genuine a b c d z) x
    (fun y ih => fstep y (fun z l => ih z ((lt_std ..).mp l)))

theorem strong5 {F : ∀ A : World, A.N → A.N → A.N → A.N → A.N → A.N → Prop}
    (defn : ∀ {Γ : Context} {a b c d f x : Value Γ}, Term Γ a → Term Γ b → Term Γ c → Term Γ d → Term Γ f → Term Γ x → 
      Def Γ (fun A z => F A (a A z) (b A z) (c A z) (d A z) (f A z) (x A z)))
    (A : World) (a b c d f : A.N)
    (step : ∀ x, (∀ y, y<x → F A a b c d f y) → F A a b c d f x) : ∀ x, F A a b c d f x := by
  suffices p : ∀ a b c d f, (∀ x, (∀ y, y<x → F A a b c d f y) → F A a b c d f x) → ∀ x, F A a b c d f x
    from p a b c d f step
  apply Arith.transfer (P:=fun A => ∀ a b c d f, (∀ x, (∀ y, y<x → F A a b c d f y) → F A a b c d f x) → ∀ x, F A a b c d f x)
  · repeat' first | arith_step | apply defn
  intro a b c d f fstep x
  exact Nat.strongRecOn (motive:=fun z => F genuine a b c d f z) x
    (fun y ih => fstep y (fun z l => ih z ((lt_std ..).mp l)))

theorem strong6 {F : ∀ A : World, A.N → A.N → A.N → A.N → A.N → A.N → A.N → Prop}
    (defn : ∀ {Γ : Context} {a b c d f g x : Value Γ}, Term Γ a → Term Γ b → Term Γ c → Term Γ d → Term Γ f → Term Γ g → Term Γ x → 
      Def Γ (fun A z => F A (a A z) (b A z) (c A z) (d A z) (f A z) (g A z) (x A z)))
    (A : World) (a b c d f g : A.N)
    (step : ∀ x, (∀ y, y<x → F A a b c d f g y) → F A a b c d f g x) : ∀ x, F A a b c d f g x := by
  suffices p : ∀ a b c d f g, (∀ x, (∀ y, y<x → F A a b c d f g y) → F A a b c d f g x) → ∀ x, F A a b c d f g x
    from p a b c d f g step
  apply Arith.transfer (P:=fun A => ∀ a b c d f g, (∀ x, (∀ y, y<x → F A a b c d f g y) → F A a b c d f g x) → ∀ x, F A a b c d f g x)
  · repeat' first | arith_step | apply defn
  intro a b c d f g fstep x
  exact Nat.strongRecOn (motive:=fun z => F genuine a b c d f g z) x
    (fun y ih => fstep y (fun z l => ih z ((lt_std ..).mp l)))

theorem strong7 {F : ∀ A : World, A.N → A.N → A.N → A.N → A.N → A.N → A.N → A.N → Prop}
    (defn : ∀ {Γ : Context} {a b c d f g h x : Value Γ}, Term Γ a → Term Γ b → Term Γ c → Term Γ d → Term Γ f → Term Γ g → Term Γ h → Term Γ x → 
      Def Γ (fun A z => F A (a A z) (b A z) (c A z) (d A z) (f A z) (g A z) (h A z) (x A z)))
    (A : World) (a b c d f g h : A.N)
    (step : ∀ x, (∀ y, y<x → F A a b c d f g h y) → F A a b c d f g h x) : ∀ x, F A a b c d f g h x := by
  suffices p : ∀ a b c d f g h, (∀ x, (∀ y, y<x → F A a b c d f g h y) → F A a b c d f g h x) → ∀ x, F A a b c d f g h x
    from p a b c d f g h step
  apply Arith.transfer (P:=fun A => ∀ a b c d f g h, (∀ x, (∀ y, y<x → F A a b c d f g h y) → F A a b c d f g h x) → ∀ x, F A a b c d f g h x)
  · repeat' first | arith_step | apply defn
  intro a b c d f g h fstep x
  exact Nat.strongRecOn (motive:=fun z => F genuine a b c d f g h z) x
    (fun y ih => fstep y (fun z l => ih z ((lt_std ..).mp l)))

theorem strong8 {F : ∀ A : World, A.N → A.N → A.N → A.N → A.N → A.N → A.N → A.N → A.N → Prop}
    (defn : ∀ {Γ : Context} {a b c d f g h i x : Value Γ}, Term Γ a → Term Γ b → Term Γ c → Term Γ d → Term Γ f → Term Γ g → Term Γ h → Term Γ i → Term Γ x → 
      Def Γ (fun A z => F A (a A z) (b A z) (c A z) (d A z) (f A z) (g A z) (h A z) (i A z) (x A z)))
    (A : World) (a b c d f g h i : A.N)
    (step : ∀ x, (∀ y, y<x → F A a b c d f g h i y) → F A a b c d f g h i x) : ∀ x, F A a b c d f g h i x := by
  suffices p : ∀ a b c d f g h i, (∀ x, (∀ y, y<x → F A a b c d f g h i y) → F A a b c d f g h i x) → ∀ x, F A a b c d f g h i x
    from p a b c d f g h i step
  apply Arith.transfer (P:=fun A => ∀ a b c d f g h i, (∀ x, (∀ y, y<x → F A a b c d f g h i y) → F A a b c d f g h i x) → ∀ x, F A a b c d f g h i x)
  · repeat' first | arith_step | apply defn
  intro a b c d f g h i fstep x
  exact Nat.strongRecOn (motive:=fun z => F genuine a b c d f g h i z) x
    (fun y ih => fstep y (fun z l => ih z ((lt_std ..).mp l)))

#print axioms strong8

end
end GapStudy.ThreeSort.Local.Arith.Moves
