import GapBridge.YCertificate

/-! Direct path from the standard 1-Y seed to a word above the proposed
gap candidate. Every step uses kernel reduction and original expansion. -/
namespace OneY.Star
open Numeric YCertificate
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def w_1_4 : ZeroY.Expr := ⟨[1, 4], by simp [ZeroY.Legal]⟩
def w_1_3_9 : ZeroY.Expr := ⟨[1, 3, 9], by simp [ZeroY.Legal]⟩
theorem step0 : expand w_1_4 2 = w_1_3_9 := by
  let b : BadAt (base w_1_4) 2 0 1 0 := by
    exact ⟨by rfl,by rfl⟩
  apply ZeroY.Expr.ext
  erw [computed (x:=1) _ _ rfl b, below _ b (show 0 < 2 by decide), below _ b (show 1 < 2 by decide), level_zero]
  decide +kernel

def w_1_3_5 : ZeroY.Expr := ⟨[1, 3, 5], by simp [ZeroY.Legal]⟩
def w_1_3_4_7 : ZeroY.Expr := ⟨[1, 3, 4, 7], by simp [ZeroY.Legal]⟩
theorem lower1 : ExpansionPath w_1_3_9 w_1_3_5 :=
  YCertificate.lower _ _ rfl rfl (by decide) (by decide)
theorem step1 : expand w_1_3_5 1 = w_1_3_4_7 := by
  let b : BadAt (base w_1_3_5) 1 0 2 0 := by
    exact ⟨by rfl,by rfl⟩
  apply ZeroY.Expr.ext
  erw [computed (x:=2) _ _ rfl b, below _ b (show 0 < 1 by decide), level_zero]
  decide +kernel

def w_1_3_4_3 : ZeroY.Expr := ⟨[1, 3, 4, 3], by simp [ZeroY.Legal]⟩
def w_1_3_4_2_5_9 : ZeroY.Expr := ⟨[1, 3, 4, 2, 5, 9], by simp [ZeroY.Legal]⟩
theorem lower2 : ExpansionPath w_1_3_4_7 w_1_3_4_3 :=
  YCertificate.lower _ _ rfl rfl (by decide) (by decide)
theorem step2 : expand w_1_3_4_3 1 = w_1_3_4_2_5_9 := by
  let b : BadAt (base w_1_3_4_3) 1 0 3 0 := by
    exact ⟨by rfl,by rfl⟩
  apply ZeroY.Expr.ext
  erw [computed (x:=3) _ _ rfl b, below _ b (show 0 < 1 by decide), level_zero]
  decide +kernel

def w_1_3_4_2_5_8_11 : ZeroY.Expr := ⟨[1, 3, 4, 2, 5, 8, 11], by simp [ZeroY.Legal]⟩
theorem step3 : expand w_1_3_4_2_5_9 2 = w_1_3_4_2_5_8_11 := by
  let b : BadAt (base w_1_3_4_2_5_9) 0 1 5 4 := by
    exact ⟨by rfl,by rfl⟩
  apply ZeroY.Expr.ext
  erw [computed (x:=5) _ _ rfl b, active]
  decide +kernel

def w_1_3_4_2_5_8_10_15_20 : ZeroY.Expr := ⟨[1, 3, 4, 2, 5, 8, 10, 15, 20], by simp [ZeroY.Legal]⟩
theorem step4 : expand w_1_3_4_2_5_8_11 1 = w_1_3_4_2_5_8_10_15_20 := by
  let b : BadAt (base w_1_3_4_2_5_8_11) 1 0 6 3 := by
    exact ⟨by rfl,by rfl⟩
  apply ZeroY.Expr.ext
  erw [computed (x:=6) _ _ rfl b, below _ b (show 0 < 1 by decide), level_zero]
  decide +kernel

def w_1_3_4_2_5_8_10_15 : ZeroY.Expr := ⟨[1, 3, 4, 2, 5, 8, 10, 15], by simp [ZeroY.Legal]⟩
theorem trim4 : ExpansionPath w_1_3_4_2_5_8_10_15_20 w_1_3_4_2_5_8_10_15 := path_take w_1_3_4_2_5_8_10_15_20 8
def w_1_3_4_2_5_8_10_5 : ZeroY.Expr := ⟨[1, 3, 4, 2, 5, 8, 10, 5], by simp [ZeroY.Legal]⟩
def w_1_3_4_2_5_8_10_4_9_14_18 : ZeroY.Expr := ⟨[1, 3, 4, 2, 5, 8, 10, 4, 9, 14, 18], by simp [ZeroY.Legal]⟩
theorem lower5 : ExpansionPath w_1_3_4_2_5_8_10_15 w_1_3_4_2_5_8_10_5 :=
  YCertificate.lower _ _ rfl rfl (by decide) (by decide)
theorem step5 : expand w_1_3_4_2_5_8_10_5 1 = w_1_3_4_2_5_8_10_4_9_14_18 := by
  let b : BadAt (base w_1_3_4_2_5_8_10_5) 1 0 7 3 := by
    exact ⟨by rfl,by rfl⟩
  apply ZeroY.Expr.ext
  erw [computed (x:=7) _ _ rfl b, below _ b (show 0 < 1 by decide), level_zero]
  decide +kernel

def w_1_3_4_2_5_8_10_4_9_14_17_23_29 : ZeroY.Expr := ⟨[1, 3, 4, 2, 5, 8, 10, 4, 9, 14, 17, 23, 29], by simp [ZeroY.Legal]⟩
theorem step6 : expand w_1_3_4_2_5_8_10_4_9_14_18 1 = w_1_3_4_2_5_8_10_4_9_14_17_23_29 := by
  let b : BadAt (base w_1_3_4_2_5_8_10_4_9_14_18) 0 2 10 7 := by
    exact ⟨by rfl,by rfl⟩
  apply ZeroY.Expr.ext
  erw [computed (x:=10) _ _ rfl b, active]
  decide +kernel

def ceiling : ZeroY.Expr := ⟨[1, 3, 4, 2, 5, 8, 10, 4, 9, 14, 17, 23], by simp [ZeroY.Legal]⟩
theorem trim6 : ExpansionPath w_1_3_4_2_5_8_10_4_9_14_17_23_29 ceiling := path_take w_1_3_4_2_5_8_10_4_9_14_17_23_29 12
theorem ceiling_path : ExpansionPath (.seed 3) ceiling := by
  have h0 : ExpansionPath (.seed 3) w_1_4 := .refl _
  have z0 := (ExpansionPath.tail h0 2)
  rw [step0] at z0
  have m0 := z0
  have h1 := m0.trans lower1
  have z1 := (ExpansionPath.tail h1 1)
  rw [step1] at z1
  have m1 := z1
  have h2 := m1.trans lower2
  have z2 := (ExpansionPath.tail h2 1)
  rw [step2] at z2
  have m2 := z2
  have h3 := m2
  have z3 := (ExpansionPath.tail h3 2)
  rw [step3] at z3
  have m3 := z3
  have h4 := m3
  have z4 := (ExpansionPath.tail h4 1)
  rw [step4] at z4
  have m4 := z4.trans trim4
  have h5 := m4.trans lower5
  have z5 := (ExpansionPath.tail h5 1)
  rw [step5] at z5
  have m5 := z5
  have h6 := m5
  have z6 := (ExpansionPath.tail h6 1)
  rw [step6] at z6
  have m6 := z6.trans trim6
  exact m6

#print axioms ceiling_path
end OneY.Star
