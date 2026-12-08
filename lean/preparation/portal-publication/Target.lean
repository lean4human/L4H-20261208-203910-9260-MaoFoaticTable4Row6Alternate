import Mathlib

/-- Read each cycle from its maximum, including singleton cycles, and order the cycles
by increasing maximum. -/
def MaoFoaticRow6Alternate.canonicalWord {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    List (Fin (n + 1)) :=
  let maxima := Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x
  (maxima.sort (· ≤ ·)).flatMap fun x => if p x = x then [x] else p.toList x

/-- Read the concatenated cycles as a one-line permutation. -/
noncomputable def MaoFoaticRow6Alternate.foata {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  Function.invFun (fun w : Equiv.Perm (Fin (n + 1)) => List.ofFn fun i => w i)
    (MaoFoaticRow6Alternate.canonicalWord p)

/-- The rotated inverse D applies inversion, position reversal and value complementation. -/
def MaoFoaticRow6Alternate.rotatedInverse {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  (Fin.revPerm.trans p.symm).trans Fin.revPerm

/-- The I–D action applies Foata, inversion, inverse Foata, and D in that order. -/
noncomputable def MaoFoaticRow6Alternate.action {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  MaoFoaticRow6Alternate.rotatedInverse
    (Function.invFun (@MaoFoaticRow6Alternate.foata n) (MaoFoaticRow6Alternate.foata p).symm)

/-- Paper label j is represented by index j − 1. -/
def MaoFoaticRow6Alternate.fix {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  if p i = i then 1 else 0

/-- Peter Mao, Foatic Homomesy, arXiv:2610.40882v1, Table 4 row 6 and caption.
The alternate function is the negative of the last fixed-point indicator. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p : Equiv.Perm (Fin (n + 1))),
    MaoFoaticRow6Alternate.fix p 0 - MaoFoaticRow6Alternate.fix p (Fin.last n) =
      (-MaoFoaticRow6Alternate.fix p (Fin.last n)) -
        (-MaoFoaticRow6Alternate.fix (MaoFoaticRow6Alternate.action p) (Fin.last n))
