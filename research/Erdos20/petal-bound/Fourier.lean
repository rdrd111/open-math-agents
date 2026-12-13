import Extension

/-! The character sum in (1). We work over an arbitrary field and
assume the chosen multiplicative character of the additive integers
has exact period D, with D invertible in the field. -/
namespace Extension
open Lean.Grind
open scoped Classical
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K]

def lineSum (χ : Int → K) (base step : Int) : Nat → K
  | 0 => 0
  | n+1 => lineSum χ base step n + χ (base + (n:Int)*step)

theorem telescoping (χ : Int → K)
    (hχ : ∀ a b, χ (a+b) = χ a * χ b) (base step : Int) (n : Nat) :
    lineSum χ base step n * χ step + χ base =
      lineSum χ base step n + χ (base + (n:Int)*step) := by
  induction n with
  | zero => simp [lineSum]; grind
  | succ n ih =>
    rw [lineSum, Int.natCast_succ,
      show base + (↑n+1)*step = base + (↑n:Int)*step + step by grind,
      hχ (base + (↑n:Int)*step) step]
    grind

theorem vanishes (χ : Int → K) {D : Nat}
    (hχ : ∀ a b, χ (a+b) = χ a * χ b)
    (hker : ∀ a, χ a = 1 ↔ a % (D:Int) = 0)
    (base step : Int) (hs : step % (D:Int) ≠ 0) :
    lineSum χ base step D = 0 := by
  have he := telescoping χ hχ base step D
  have h1 : χ ((D:Int)*step) = 1 := (hker _).mpr (Int.mul_emod_right _ _)
  have h2 : χ step ≠ 1 := fun h => hs ((hker _).mp h)
  rw [hχ base _, h1] at he
  grind

theorem constant_sum (χ : Int → K) (h0 : χ 0 = 1) (D : Nat) :
    lineSum χ 0 0 D = (NatCast.natCast D : K) := by
  induction D with
  | zero => exact (Semiring.natCast_zero (α := K)).symm
  | succ n ih =>
    rw [lineSum, ih, Int.mul_zero, Int.add_zero, h0]
    exact (Semiring.natCast_succ (α := K) n).symm

theorem total_zero (c : Nat) (f : Fin c → Int) (h : ∀ i, f i = 0) :
    total c f = 0 := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [total, h 0, ih _ (fun i => h i.succ), Int.add_zero]

/-- The phase contributed by a representative at last coordinate 0,
including the designated source's compensating phase. The intercept
coordinate cancels between each target and its copy of the source. -/
def basePhase {c m : Nat} (x : Fin m → Int) (y : Fin c → Fin m → Int)
    (r : Fin m → Int) : Int :=
  total c (fun z => dot r (y z) - dot r x)

/-- Every individual coset yields the requested tuple with coefficient
one. Every other tuple has coefficient zero. -/
theorem coefficient {m c D : Nat} {Q : Int}
    (x : Fin m → Int) (y : Fin c → Fin m → Int) (r : Fin m → Int)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ Q)
    (hy : ∀ z i, 0 ≤ y z i ∧ y z i ≤ Q)
    (hD : (c : Int) * ((m : Int) * (Q*Q)) < (D : Int))
    (χ : Int → K) (hχ : ∀ a b, χ (a+b) = χ a * χ b)
    (hker : ∀ a, χ a = 1 ↔ a % (D:Int) = 0)
    (hinv : (NatCast.natCast D : K) ≠ 0) :
    (NatCast.natCast D : K)⁻¹ * lineSum χ (basePhase x y r) (-total c (fun z => dist x (y z))) D =
      (if ∀ z, y z = x then 1 else 0) := by
  have sep := separation x y hx hy hD
  split
  next h =>
    have h1 : basePhase x y r = 0 :=
      total_zero _ _ (fun i => by rw [h i, Int.sub_self])
    have h2 : total c (fun z => dist x (y z)) = 0 :=
      total_zero _ _ (fun i => (dist_spec hx (hy i)).2.2.mpr (h i))
    have h0 := (hker 0).mpr (Int.zero_emod _)
    rw [h1, h2, Int.neg_zero, constant_sum χ h0, Field.inv_mul_cancel hinv]
  next h =>
    have hn : (-total c (fun z => dist x (y z))) % (D : Int) ≠ 0 := by
      unfold Ne
      rw [← Int.dvd_iff_emod_eq_zero, Int.dvd_neg, Int.dvd_iff_emod_eq_zero]
      exact fun he => h (sep.mp he)
    rw [vanishes χ hχ hker _ _ hn, Semiring.mul_zero]

end Extension
