-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour

open D5.S3.Combinatorics.FundamentalBijection

private theorem foata_eq (n : ℕ) :
    @MaoFoaticRow6Alternate.foata n = @MaoFoatic.foataForward n := by
  let oneLine : Equiv.Perm (Fin (n + 1)) → List (Fin (n + 1)) :=
    fun w => List.ofFn fun i => w i
  have hinj : Function.Injective oneLine := by
    intro w v h
    apply Equiv.ext
    intro i
    exact congrFun (List.ofFn_injective h : (fun j => w j) = (fun j => v j)) i
  funext p
  have hcanonical : MaoFoaticRow6Alternate.canonicalWord p = MaoFoatic.canonicalWord p := by
    unfold MaoFoaticRow6Alternate.canonicalWord MaoFoatic.canonicalWord MaoFoatic.cycleMaxima
    rw [show (Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x) =
        Finset.univ.filter (MaoFoatic.IsCycleMax p) by
      ext x
      simp [MaoFoatic.IsCycleMax]]
    rfl
  have hword : oneLine (MaoFoatic.foataForward p) = MaoFoaticRow6Alternate.canonicalWord p := by
    rw [hcanonical]
    change List.ofFn (fun i => MaoFoatic.foataForward p i) = MaoFoatic.canonicalWord p
    apply List.ext_getElem
    · simp [MaoFoatic.length_canonicalWord]
    · intro i hi hj
      rw [List.getElem_ofFn]
      rfl
  change Function.invFun oneLine (MaoFoaticRow6Alternate.canonicalWord p) = MaoFoatic.foataForward p
  rw [← hword, Function.leftInverse_invFun hinj]

private theorem inverse_foata_eq (n : ℕ) (w : Equiv.Perm (Fin (n + 1))) :
    Function.invFun (@MaoFoatic.foataForward n) w = MaoFoatic.foataInverse w := by
  have hinj : Function.Injective (@MaoFoatic.foataForward n) :=
    (@MaoFoatic.foata n).injective
  exact (congrArg (Function.invFun (@MaoFoatic.foataForward n))
    (MaoFoatic.foataForward_foataInverse w)).symm.trans
    (Function.leftInverse_invFun hinj (MaoFoatic.foataInverse w))

private theorem row6_action_eq (n : ℕ) (p : Equiv.Perm (Fin (n + 1))) :
    MaoFoaticRow6Alternate.action p =
      MaoFoaticTableFour.foatic Equiv.symm MaoFoaticTableFour.antidiagonal p := by
  unfold MaoFoaticRow6Alternate.action
  rw [foata_eq n, inverse_foata_eq n]
  rfl

private theorem inversion_fixed {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    p.symm i = i ↔ p i = i := by
  rw [Equiv.symm_apply_eq, eq_comm]

private theorem inverse_foata_fixes_first {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) :
    MaoFoatic.foataInverse w 0 = 0 ↔ w 0 = 0 := by
  rw [← MaoFoatic.canonical_starts_first_iff_fixes_first, MaoFoatic.foataForward_foataInverse]

private theorem rotated_inverse_fixes_last {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) :
    MaoFoaticTableFour.antidiagonal w (Fin.last n) = Fin.last n ↔ w 0 = 0 := by
  change (w.symm (Fin.last n).rev).rev = Fin.last n ↔ w 0 = 0
  rw [Fin.rev_last, Fin.rev_eq_iff, Fin.rev_last, inversion_fixed]

private theorem last_indicators_eq {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    MaoFoatic.fix (MaoFoaticTableFour.foatic Equiv.symm MaoFoaticTableFour.antidiagonal p)
        (Fin.last n) =
      MaoFoatic.fix (MaoFoaticTableFour.foatic MaoFoaticTableFour.antidiagonal Equiv.symm p)
        (Fin.last n) := by
  have row6_fixed :
      MaoFoaticTableFour.antidiagonal (MaoFoatic.foataInverse (MaoFoatic.foataForward p).symm)
        (Fin.last n) = Fin.last n ↔ p 0 = 0 := by
    rw [rotated_inverse_fixes_last, inverse_foata_fixes_first,
      inversion_fixed, MaoFoatic.canonical_starts_first_iff_fixes_first]
  have row7_fixed :
      (MaoFoatic.foataInverse (MaoFoaticTableFour.antidiagonal (MaoFoatic.foataForward p))).symm
        (Fin.last n) = Fin.last n ↔ p 0 = 0 := by
    rw [inversion_fixed, ← MaoFoatic.canonical_ends_max_iff_fixes_max,
      MaoFoatic.foataForward_foataInverse, rotated_inverse_fixes_last,
      MaoFoatic.canonical_starts_first_iff_fixes_first]
  unfold MaoFoatic.fix MaoFoaticTableFour.foatic
  simp only [row6_fixed, row7_fixed]

/-- At each input, the two caption identities for rows 6 and 7 are equivalent. -/
theorem MaoFoaticRow6Alternate.iff_row7_alternate (n : ℕ) (p : Equiv.Perm (Fin (n + 1))) :
    (MaoFoaticRow6Alternate.fix p 0 - MaoFoaticRow6Alternate.fix p (Fin.last n) =
      (-MaoFoaticRow6Alternate.fix p (Fin.last n)) -
        (-MaoFoaticRow6Alternate.fix (MaoFoaticRow6Alternate.action p) (Fin.last n))) ↔
    (MaoFoatic.fix p 0 - MaoFoatic.fix p (Fin.last n) =
      (-MaoFoatic.fix p (Fin.last n)) -
        (-MaoFoatic.fix
          (MaoFoaticTableFour.foatic MaoFoaticTableFour.antidiagonal Equiv.symm p) (Fin.last n))) := by
  rw [row6_action_eq]
  change (_ = _ - (-MaoFoatic.fix
      (MaoFoaticTableFour.foatic Equiv.symm MaoFoaticTableFour.antidiagonal p) (Fin.last n))) ↔ _
  rw [last_indicators_eq]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n p
  exact (MaoFoaticRow6Alternate.iff_row7_alternate n p).mpr
    (MaoFoaticTableFour.table4_row7_alternate p)
