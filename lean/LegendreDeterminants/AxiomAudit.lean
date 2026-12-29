module

public import LegendreDeterminants.ArithmeticInvariants
public import LegendreDeterminants.BorderedMinor
public import LegendreDeterminants.CyclotomicResidues
public import LegendreDeterminants.ToeplitzKernels
public import LegendreDeterminants.MainTheorems

@[expose] public section

/-!
# Compile-Time Kernel Axiom Audit for All Main Theorems and Concrete Verifications

Each `#guard_msgs in #print axioms` block below fails compilation if the audited theorem or
definition depends on `sorryAx` or any custom axiom outside Lean 4's foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool` / `Lean.trustCompiler` only
if never used — here every audited declaration depends purely on a subset of
`[propext, Classical.choice, Quot.sound]`).
-/

/-- info: 'LegendreDeterminants.Dp_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.Dp_pos

/-- info: 'LegendreDeterminants.np_integrality_and_positivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.np_integrality_and_positivity

/-- info: 'LegendreDeterminants.dp_integrality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.dp_integrality

/-- info: 'LegendreDeterminants.dirichlet_half_interval_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.dirichlet_half_interval_sum

/-- info: 'LegendreDeterminants.bordered_minor_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.bordered_minor_reduction

/-- info: 'LegendreDeterminants.bordered_minor_r0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.bordered_minor_r0

/-- info: 'LegendreDeterminants.bordered_minor_r1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.bordered_minor_r1

/-- info: 'LegendreDeterminants.bordered_minor_r2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.bordered_minor_r2

/-- info: 'LegendreDeterminants.cyclic_col_shift_rank3_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.cyclic_col_shift_rank3_reduction

/-- info: 'LegendreDeterminants.thm_1_2_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_2_mod3

/-- info: 'LegendreDeterminants.thm_1_3_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_3_mod1

/-- info: 'LegendreDeterminants.thm_1_4_i_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_i_mod1

/-- info: 'LegendreDeterminants.thm_1_4_i_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_i_mod3

/-- info: 'LegendreDeterminants.thm_1_4_ii_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_ii_mod1

/-- info: 'LegendreDeterminants.thm_1_4_ii_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_ii_mod3

/-- info: 'LegendreDeterminants.thm_1_4_iii_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_iii_mod1

/-- info: 'LegendreDeterminants.thm_1_4_iii_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_iii_mod3

/-- info: 'LegendreDeterminants.chapman_2003_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.chapman_2003_conjecture

/-- info: 'LegendreDeterminants.thm_1_4_iv_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_iv_mod1

/-- info: 'LegendreDeterminants.thm_1_4_iv_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_iv_mod3

/-- info: 'LegendreDeterminants.thm_1_4_v_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_v_mod1

/-- info: 'LegendreDeterminants.thm_1_4_v_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_v_mod3

/-- info: 'LegendreDeterminants.thm_1_4_vi_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_vi_mod1

/-- info: 'LegendreDeterminants.thm_1_4_vi_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_vi_mod3

/-- info: 'LegendreDeterminants.thm_1_4_vii_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_vii_mod1

/-- info: 'LegendreDeterminants.thm_1_4_vii_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_vii_mod3

/-- info: 'LegendreDeterminants.thm_1_4_viii_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_viii_mod1

/-- info: 'LegendreDeterminants.thm_1_4_viii_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_4_viii_mod3

/-- info: 'LegendreDeterminants.neg_chiK_two_eq_pow_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.neg_chiK_two_eq_pow_mod3

/-- info: 'LegendreDeterminants.thm_1_5_ren_sun_new_dp_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_5_ren_sun_new_dp_mod1

/-- info: 'LegendreDeterminants.thm_1_5_ren_sun_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_5_ren_sun_mod3

/-- info: 'LegendreDeterminants.thm_1_5_ren_sun_mod3_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_5_ren_sun_mod3_pow

/-- info: 'LegendreDeterminants.thm_1_6A_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_6A_mod1

/-- info: 'LegendreDeterminants.thm_1_6B_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_6B_mod1

/-- info: 'LegendreDeterminants.thm_1_6A_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_6A_mod3

/-- info: 'LegendreDeterminants.thm_1_6B_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_6B_mod3

/-- info: 'LegendreDeterminants.thm_1_7_i_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_7_i_mod1

/-- info: 'LegendreDeterminants.thm_1_7_i_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_7_i_mod3

/-- info: 'LegendreDeterminants.thm_1_7_ii_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_7_ii_mod1

/-- info: 'LegendreDeterminants.thm_1_7_ii_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_7_ii_mod3

/-- info: 'LegendreDeterminants.thm_1_7_iii_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_7_iii_mod1

/-- info: 'LegendreDeterminants.thm_1_7_iii_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_7_iii_mod3

/-- info: 'LegendreDeterminants.thm_1_7_iv_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_7_iv_mod1

/-- info: 'LegendreDeterminants.thm_1_7_iv_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_7_iv_mod3

/-- info: 'LegendreDeterminants.thm_1_8_i_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_8_i_mod1

/-- info: 'LegendreDeterminants.thm_1_8_i_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_8_i_mod3

/-- info: 'LegendreDeterminants.thm_1_8_ii_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_8_ii_mod1

/-- info: 'LegendreDeterminants.thm_1_8_ii_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_8_ii_mod3

/-- info: 'LegendreDeterminants.thm_1_8_iii_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_8_iii_mod1

/-- info: 'LegendreDeterminants.thm_1_8_iii_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_8_iii_mod3

/-- info: 'LegendreDeterminants.thm_1_8_iv_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_8_iv_mod1

/-- info: 'LegendreDeterminants.thm_1_8_iv_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_8_iv_mod3

/-- info: 'LegendreDeterminants.thm_1_8_v_new_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_8_v_new_mod1

/-- info: 'LegendreDeterminants.thm_1_8_v_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_8_v_mod3

/-- info: 'LegendreDeterminants.thm_1_9_i_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_9_i_mod1

/-- info: 'LegendreDeterminants.thm_1_9_i_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_9_i_mod3

/-- info: 'LegendreDeterminants.thm_1_9_ii_new_np_mod1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_9_ii_new_np_mod1

/-- info: 'LegendreDeterminants.thm_1_9_ii_mod3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.thm_1_9_ii_mod3

/-- info: 'LegendreDeterminants.hankelBridge5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.hankelBridge5

/-- info: 'LegendreDeterminants.toeplitzBridge5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.toeplitzBridge5

/-- info: 'LegendreDeterminants.hankelBridge7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.hankelBridge7

/-- info: 'LegendreDeterminants.toeplitzBridge7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.toeplitzBridge7

/-- info: 'LegendreDeterminants.toeplitzBridge11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.toeplitzBridge11

/-- info: 'LegendreDeterminants.toeplitzBridge13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.toeplitzBridge13

/-- info: 'LegendreDeterminants.unconditional_p5_new_thm_1_8_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p5_new_thm_1_8_v

/-- info: 'LegendreDeterminants.unconditional_p5_thm_1_9_ii_np' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p5_thm_1_9_ii_np

/-- info: 'LegendreDeterminants.unconditional_p5_ren_sun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p5_ren_sun

/-- info: 'LegendreDeterminants.unconditional_p7_chapman_and_conj_3_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p7_chapman_and_conj_3_3

/-- info: 'LegendreDeterminants.unconditional_p7_ren_sun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p7_ren_sun

/-- info: 'LegendreDeterminants.unconditional_p11_chapman_2003' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p11_chapman_2003

/-- info: 'LegendreDeterminants.unconditional_p11_conj_3_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p11_conj_3_3

/-- info: 'LegendreDeterminants.unconditional_p11_conj_4_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p11_conj_4_7

/-- info: 'LegendreDeterminants.unconditional_p11_ren_sun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p11_ren_sun

/-- info: 'LegendreDeterminants.unconditional_p13_conj_3_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p13_conj_3_3

/-- info: 'LegendreDeterminants.unconditional_p13_conj_4_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p13_conj_4_7

/-- info: 'LegendreDeterminants.unconditional_p13_ren_sun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreDeterminants.unconditional_p13_ren_sun
