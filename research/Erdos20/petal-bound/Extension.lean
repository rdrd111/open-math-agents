import Std

/-! Arithmetic of the Fourier extension lemma from PetalBound.tex.
The argument below is independent of the choice of coefficient field. -/
namespace Extension

def total : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun i => f i.succ)

theorem bounded_total (n : Nat) (f : Fin n → Int) (M : Int)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ M) :
    0 ≤ total n f ∧ total n f ≤ (n : Int) * M ∧
      (total n f = 0 ↔ ∀ i, f i = 0) := by
  induction n with
  | zero =>
    simp [total]
  | succ n ih =>
    have hh := ih (fun i => f i.succ) (fun i => h i.succ)
    have h0 := h 0
    rw [total, Int.natCast_succ, Int.add_mul, Int.one_mul]
    refine ⟨by omega, by omega, ?_⟩
    constructor
    · intro he i
      have ht := hh.2.2.mp (by omega)
      exact Fin.cases (by omega) ht i
    · intro he
      rw [he 0, hh.2.2.mpr (fun i => he i.succ), Int.add_zero]

theorem square_bound (x y Q : Int) (hx : 0 ≤ x ∧ x ≤ Q) (hy : 0 ≤ y ∧ y ≤ Q) :
    0 ≤ (y-x)*(y-x) ∧ (y-x)*(y-x) ≤ Q*Q := by
  by_cases hh : x ≤ y
  · have h : 0 ≤ y-x := by omega
    exact ⟨Int.mul_nonneg h h, Int.mul_self_le_mul_self h (by omega)⟩
  · have h : 0 ≤ x-y := by omega
    rw [show (y-x)*(y-x) = (x-y)*(x-y) by grind]
    exact ⟨Int.mul_nonneg h h, Int.mul_self_le_mul_self h (by omega)⟩

def dist {m : Nat} (x y : Fin m → Int) : Int :=
  total m (fun i => (y i-x i)*(y i-x i))

theorem dist_spec {m : Nat} {x y : Fin m → Int} {Q : Int}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ Q) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Q) :
    0 ≤ dist x y ∧ dist x y ≤ (m : Int) * (Q*Q) ∧ (dist x y = 0 ↔ y = x) := by
  obtain ⟨lo, hi, he⟩ := bounded_total m _ _ (fun i => square_bound _ _ _ (hx i) (hy i))
  refine ⟨lo, hi, he.trans ?_⟩
  constructor
  · intro h
    funext i
    have := Int.mul_eq_zero.mp (h i)
    omega
  · intro h i
    simp [h]

/-- At modulus D > c*m*(q-1)^2 there is no nontrivial target tuple
that can pass the zero-frequency condition. Q denotes q-1. -/
theorem separation {c m : Nat} {Q D : Int}
    (x : Fin m → Int) (y : Fin c → Fin m → Int)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ Q)
    (hy : ∀ z i, 0 ≤ y z i ∧ y z i ≤ Q)
    (hD : (c : Int) * ((m : Int) * (Q*Q)) < D) :
    total c (fun z => dist x (y z)) % D = 0 ↔ ∀ z, y z = x := by
  have one (z : Fin c) := dist_spec hx (hy z)
  have s := bounded_total c (fun z => dist x (y z)) ((m : Int)*(Q*Q))
    (fun z => ⟨(one z).1, (one z).2.1⟩)
  rw [Int.emod_eq_of_lt s.1 (by omega), s.2.2]
  exact forall_congr' (fun z => (one z).2.2)

def dot {m : Nat} (x y : Fin m → Int) := total m (fun i => x i * y i)

/-- The direction and label lift have dot product minus squared distance. -/
theorem phase {m : Nat} (x y : Fin m → Int) :
    -dot x x + 2 * dot x y - dot y y = -dist x y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hh := ih (fun i => x i.succ) (fun i => y i.succ)
    unfold dot dist at *
    simp only [total]
    dsimp only at hh
    have eq : (y 0 - x 0)*(y 0 - x 0) =
        y 0 * y 0 - 2 * (x 0 * y 0) + x 0 * x 0 := by grind
    omega

/- Coordinates other than the last are indexed by an arbitrary type ι.
For direction (u,-1), the representative of (t,last) is (t+last*u,0).
Conversely that representative and the final coordinate determine t. -/
variable {ι : Type}

def rep (D : Int) (u t : ι → Int) (last : Int) : ι → Int :=
  fun i => (t i + last * u i) % D
def lift (D : Int) (u r : ι → Int) (last : Int) : ι → Int :=
  fun i => (r i - last * u i) % D

theorem rep_lift (D : Int) (u r : ι → Int) (last : Int)
    (hr : ∀ i, 0 ≤ r i ∧ r i < D) : rep D u (lift D u r last) last = r := by
  funext i
  unfold rep lift
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.sub_add_cancel]
  exact Int.emod_eq_of_lt (hr i).1 (hr i).2

theorem lift_rep (D : Int) (u t : ι → Int) (last : Int)
    (ht : ∀ i, 0 ≤ t i ∧ t i < D) : lift D u (rep D u t last) last = t := by
  funext i
  unfold rep lift
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, Int.add_sub_cancel]
  exact Int.emod_eq_of_lt (ht i).1 (ht i).2

theorem coset (D : Int) (u t : ι → Int) (last a : Int) :
    rep D u (fun i => (t i + a * u i) % D) ((last - a) % D) = rep D u t last := by
  funext i
  unfold rep
  rw [Int.add_emod, Int.emod_emod, Int.mul_emod, Int.emod_emod,
    ← Int.mul_emod, ← Int.add_emod]
  congr 1
  grind

/-- On each line each possible last coordinate has exactly one lift. -/
theorem unique_lift (D : Int) (hD : 0 < D) (u r : ι → Int) (last : Int)
    (hr : ∀ i, 0 ≤ r i ∧ r i < D) :
    ∃ t, (∀ i, 0 ≤ t i ∧ t i < D) ∧ rep D u t last = r ∧
      ∀ t', (∀ i, 0 ≤ t' i ∧ t' i < D) → rep D u t' last = r → t' = t := by
  refine ⟨lift D u r last, ?_, rep_lift D u r last hr, ?_⟩
  · intro i
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hD⟩
  · intro t' ht he
    rw [← he]
    exact (lift_rep D u t' last ht).symm

end Extension
