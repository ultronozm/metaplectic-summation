module

public import MetaplecticSummation.FinitePlaceNorm
public import MetaplecticSummation.Places
public import MetaplecticSummation.PowerSubgroup

/-! Finiteness of the groups of local power classes in a number field. -/

@[expose] public section

noncomputable section
namespace MetaplecticPoisson.Datum
open NumberField
variable {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]

abbrev nontrivialArchNorm (w : InfinitePlace F) : NontriviallyNormedField w.Completion where
  non_trivial := by
    refine ⟨algebraMap F w.Completion (2 : F), ?_⟩
    rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe,
      WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply, WithAbs.ofAbs_toAbs]
    have h2 : w.1 (2 : F) = 2 := by
      have h := w.map_natCast 2
      rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
      exact h
    rw [h2]
    norm_num

abbrev PowerClass (n : ℕ) (v : Place F) := (LocalField F v)ˣ ⧸ (powMonoidHom n :
  (LocalField F v)ˣ →* (LocalField F v)ˣ).range

def integralUnits (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : Subgroup (LocalField F (.inr p))ˣ where
  carrier := {u | ‖(u : LocalField F (.inr p))‖ = 1}
  one_mem' := norm_one
  mul_mem' := by intro a b ha hb; change ‖(a : LocalField F (.inr p)) * b‖ = 1; rw [norm_mul, ha, hb, one_mul]
  inv_mem' := by
    intro a ha
    change ‖((a⁻¹ : (LocalField F (.inr p))ˣ) : LocalField F (.inr p))‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, ha, inv_one]

theorem finite_power_classes (v : Place F) : Finite (PowerClass n v) := by
  cases v with
  | inl w =>
    letI := nontrivialArchNorm w
    letI : ProperSpace w.Completion := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
    letI : CharZero w.Completion := charZero_of_injective_ringHom (algebraMap F w.Completion).injective
    exact finite_unit_power_quotient (K := w.Completion) n (Nat.cast_ne_zero.mpr (NeZero.ne n))
  | inr p =>
    letI : NontriviallyNormedField (p.adicCompletion F) := FinitePlace.nontriviallyNormedCompletion p
    letI : ProperSpace (p.adicCompletion F) := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
    letI : CharZero (p.adicCompletion F) := charZero_of_injective_ringHom (algebraMap F (p.adicCompletion F)).injective
    exact finite_unit_power_quotient (K := p.adicCompletion F) n (Nat.cast_ne_zero.mpr (NeZero.ne n))

end MetaplecticPoisson.Datum
