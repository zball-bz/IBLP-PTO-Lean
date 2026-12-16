import PanelTack.Receipt

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! A usable whole block supplies all its true physical prefixes. -/
open IBLP IBLP.WF030 IBLP.Shift Encodable
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

abbrev Verified (A : World) (k : A.N) := Reach A (X A k) ∧ 0<P A k
theorem Verified_def {Γ : Context} {k : Value Γ} (h0 : Term Γ k) :
    Def Γ (fun A ctx => Verified A (k A ctx)) := by
  unfold Verified
  route_form


theorem verified_std {k : ℕ} (h : Verified genuine k) :
    AtBlock (blockAt k) ∧ proper (blockAt k).X := by
  obtain ⟨T,r,g⟩ := reach_std.mp h.1
  have a : (blockAt k).X=T := by
    change History.diagram (X genuine k)=T
    rw [r,History.diagram_encode]
  have p := h.2
  rw [lt_std,P_std] at p
  have q : proper (blockAt k).X := a.symm ▸ g
  exact ⟨AtBlock.all q.path p _,q⟩

def front (A : World) (k v : A.N) := done A k (v-1)
theorem front_def {Γ : Context} {k v : Value Γ} (h0 : Term Γ k) (h1 : Term Γ v) :
    Term Γ (fun A ctx => front A (k A ctx) (v A ctx)) := by
  unfold front
  route_form

theorem front_std {k i : ℕ} (h : 0 < i) :
    front genuine k i=encode ((blockAt k).front i) := by
  rw [front,sub_std,done_std]
  change encode ((blockAt k).front (i-1+1))=_
  rw [Nat.sub_add_cancel h]

theorem order_of_block (A : World) : ∀ k, Verified A k → base A k≤P A k ∧
    P A k<size A (X A k) ∧ φ A k (P A k)=size A (Q A k)+1 ∧
    (∀ i, i<base A k → φ A k i=i) ∧
    (∀ i j, CanSend A (ctrl A k) i → CanSend A (ctrl A k) j → i<j → φ A k i<φ A k j) := by
  apply Arith.transfer (P:=fun A => ∀ k, Verified A k → base A k≤P A k ∧
    P A k<size A (X A k) ∧ φ A k (P A k)=size A (Q A k)+1 ∧
    (∀ i, i<base A k → φ A k i=i) ∧
    (∀ i j, CanSend A (ctrl A k) i → CanSend A (ctrl A k) j → i<j → φ A k i<φ A k j))
  · route_form
  intro k h
  have d := (verified_std h).1
  rw [le_std,lt_std,base_std,P_std,φ_std,add_std,Q_std,size_std,size_std,History.diagram_encode]
  refine ⟨d.ctrl.minimum,d.room,d.main_φ,?_,?_⟩
  · intro i t
    rw [lt_std] at t
    rw [φ_std];exact d.old i t
  intro i j a b l
  rw [ctrl_std,canSend_std] at a b
  rw [lt_std] at l
  rw [lt_std,φ_std,φ_std]
  exact d.toSetUp.strict a b l

theorem front_physical (A : World) : ∀ k i, Verified A k → P A k ≤ i →
    size A (front A k i)+1=φ A k i ∧
    (P A k=i → front A k i=Q A k) ∧
    front A k (i+1)=done A k i ∧
    (i≤size A (X A k) → Reach A (front A k i)) := by
  apply Arith.transfer (P:=fun A => ∀ k i, Verified A k → P A k ≤ i →
    size A (front A k i)+1=φ A k i ∧
    (P A k=i → front A k i=Q A k) ∧
    front A k (i+1)=done A k i ∧
    (i≤size A (X A k) → Reach A (front A k i)))
  · route_form
  intro k i h b
  obtain ⟨d,a⟩ := verified_std h
  rw [le_std,P_std] at b
  have y := Nat.lt_of_lt_of_le d.pos b
  erw [add_std,add_std,front_std y,front_std (Nat.succ_pos _),P_std,Q_std,done_std,
    φ_std,size_std,History.diagram_encode,le_std,size_std]
  refine ⟨d.frontLength b,fun l => ?_,rfl,?_⟩
  · exact congrArg encode (l ▸ d.before)
  intro c
  apply reach_lit.mpr
  apply proper.prefix _ (d.front_out b c)
  exact let ⟨n,r⟩ := a;⟨n,r.trans d.reaches⟩

theorem before_control (A : World) : ∀ x k, Verified A k → initial A x (drop A (X A k)) →
    size A x<size A (X A k) := by
  apply Arith.transfer (P:=fun A => ∀ x k, Verified A k → initial A x (drop A (X A k)) →
    size A x<size A (X A k))
  · route_form
  intro x k d p
  have b := (initial_std p).length_le
  rw [drop_std,History.diagram_encode,List.length_dropLast] at b
  rw [lt_std,size_std,size_std]
  exact Nat.lt_of_le_of_lt b (Nat.sub_lt (verified_std d).1.ne (by decide))


theorem Gate.verified (g : Gate A k s) : Verified A k := ⟨g.realize,g.pos⟩
theorem Verified.done (d : Verified A k) (m : P A k ≤ i) (b : i<size A (X A k)) :
    Reach A (Moves.done A k i) := by
  rw [←(front_physical A k i d m).2.2.1]
  exact (front_physical _ _ _ d (m.trans le_self_add)).2.2.2 (succ_le.mpr b)

#print axioms front_physical
#print axioms Verified.done

end
end GapStudy.ThreeSort.Local.Arith.Moves
