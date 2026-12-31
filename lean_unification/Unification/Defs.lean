import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# Verbatim `gln` Definitions and Mathlib Transcription of the Two-Error Preorder

This module contains:
1. Verbatim definitions from `constantterm/gln` (commit `9924a353b78b2920c20fdf585ae0e302d6206451`):
   - `GaussianModel/Foundations/PlanarCrossing/Defs.lean` (`namespace GaussianFoundations.Seed`),
   - `AbcConjecture/Foundations/Statement/RingIdentity.lean` (`namespace AbcFoundations`),
   - `AbcConjecture/Foundations/DiagonalArgument/RatedStatements.lean`
     (`namespace AbcFoundations.Diagonal`).
2. Clean Mathlib-only definitions (`namespace Unification`) for:
   - our transcription (`ModLe`) of the two-error modular preorder `⪯_M` from Eto
     (`arXiv:2612.39031`, Definition 4.1) and the resulting non-order statement (`NoModOrder`),
   - the 4-cycle tensors `X2`, `T1`, `T2`, `Ub`,
   - one-way axiomatized interfaces for 4-point modular spectral points (`ModSpectralPoint4`,
     `HasModSpec4`) and modular flats on the unit square (`ModularFlatOnSquare`).
-/

/-! ## 1. Verbatim `GaussianModel/Foundations/PlanarCrossing/Defs.lean` -/

namespace GaussianFoundations.Seed

variable {ι : Type*}

def ofInt (K : Type*) [IntCast K] (Z : ι → ℤ) : ι → K := fun i => Z i

@[simp] lemma ofInt_apply (K : Type*) [IntCast K] (Z : ι → ℤ) (i : ι) : ofInt K Z i = Z i := rfl

def Near (ε : ℝ) (𝓕 : Finset (ι → ℤ)) (v : ι → ℝ) : Prop :=
  ∃ u ∈ Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set (ι → ℤ))), ∀ i, |v i - u i| ≤ ε

def nearSpan (K : Type*) [Field K] (ε : ℝ) (𝓕 : Finset (ι → ℤ)) : Submodule K (ι → K) :=
  Submodule.span K (ofInt K '' {Z | Near ε 𝓕 (ofInt ℝ Z)})

def Rounds (ε : ℝ) (𝓕 : Finset (ι → ℤ)) (v : ι → ℝ) : Prop :=
  ∀ μ : ℝ, ∃ Z : ι → ℤ, Near ε 𝓕 (μ • v - ofInt ℝ Z)

def crossing (N : ℕ) (x : Fin 4 → Fin N) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def IsSquare {N : ℕ} (ab bc cd da ac bd : ℕ) (F : (Fin 4 → Fin N) → ℤ) : Prop :=
  ∃ (A : Fin N → Fin da → Fin ab → Fin ac → Bool) (B : Fin N → Fin ab → Fin bc → Fin bd → Bool)
    (C : Fin N → Fin bc → Fin cd → Fin ac → Bool) (D : Fin N → Fin cd → Fin da → Fin bd → Bool),
    ∀ x, F x = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      if A (x 0) l i p ∧ B (x 1) i j q ∧ C (x 2) j k p ∧ D (x 3) k l q then 1 else 0

def IsThin (δ : ℝ) (k : ℕ) (F : (Fin 4 → Fin (2 ^ k)) → ℤ) : Prop :=
  ∃ (θ : ℝ) (ab bc cd da ac bd : ℕ), 0 ≤ θ ∧ θ ≤ 1 ∧ IsSquare ab bc cd da ac bd F ∧
    (ab : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧ (cd : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧
    (bc : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧ (da : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧
    (ac : ℝ) ≤ 2 ^ (δ * k) ∧ (bd : ℝ) ≤ 2 ^ (δ * k)

def CrossingBuilt : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∃ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),
    (𝓕.card : ℝ) ≤ 2 ^ (δ * k) ∧ (∀ F ∈ 𝓕, IsThin δ k F) ∧
    ofInt ℚ (crossing (2 ^ k)) ∈ nearSpan ℚ (2 ^ (-(C * k))) 𝓕

def Claim : Prop := ¬ CrossingBuilt

end GaussianFoundations.Seed

/-! ## 2. Verbatim `AbcConjecture/Foundations/Statement/RingIdentity.lean` (definitions) -/

namespace AbcFoundations

def crossing (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

structure RingTerm (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

noncomputable def RingTerm.value {N : ℕ} (t : RingTerm N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ i₀₁, ∑ i₂₃, ∑ k₀₃, ∑ k₁₂, (t.table 0 (x 0) i₀₁ k₀₃ : ℝ) * (t.table 1 (x 1) i₀₁ k₁₂ : ℝ) *
    (t.table 2 (x 2) i₂₃ k₁₂ : ℝ) * (t.table 3 (x 3) i₂₃ k₀₃ : ℝ)) / 2 ^ t.h

def RingIdentity (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → RingTerm N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * crossing N x - ∑ j, (t j).value x - Z x| ≤ acc

def NoRingIdentity : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ RingIdentity N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

def NoRingIdentityHalf : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ RingIdentity N J (1 / 2) (1 / 2 ^ (C * N))

end AbcFoundations

/-! ## 3. Verbatim `AbcConjecture/Foundations/DiagonalArgument/RatedStatements.lean` -/

namespace AbcFoundations.Diagonal

open Finset

abbrev F2 := ZMod 2

def NormalForm {X : Type} (a : X → ℤ) (Good : (X → ℤ) → Prop) (J lo hi acc z : ℕ) : Prop :=
  ∃ (t : Fin J → X → ℤ) (h : Fin J → ℤ) (E Z : X → ℤ), (∀ j, Good (t j) ∧ -(lo : ℤ) ≤ h j ∧ h j < hi) ∧
    ∀ x, (a x : ℚ) = ∑ j, (2 : ℚ) ^ h j * t j x + E x / (2 : ℚ) ^ lo + (2 : ℚ) ^ hi * Z x ∧
      |(E x : ℚ) / (2 : ℚ) ^ lo| ≤ 1 / 2 ^ acc ∧ |Z x| ≤ 2 ^ z

def IsSignTensorNetworkContractionWire {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] {Leg : V → Type}
    (en : P → Bool → V) (ld : P → ℕ) (t : (∀ v, Leg v) → ℤ) : Prop :=
  ∃ A : ∀ v, Leg v → ((p : P) → Fin (2 ^ ld p)) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y : (p : P) → Fin (2 ^ ld p), ∏ v, (A v (x v) y : ℤ)

def side : Fin 4 → Bool → Fin 4 :=
  ![fun b => cond b 1 0, fun b => cond b 3 2, fun b => cond b 3 0, fun b => cond b 2 1]

def RatedCrossingExpansion : Prop :=
  ∀ ρ : ℕ, 0 < ρ → ∃ n₀ β : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
    NormalForm (crossing n) (fun t => ∃ p ≤ n, IsSignTensorNetworkContractionWire (Leg := fun _ => Fin (2 ^ n)) side ![p, p, n - p, n - p] t)
      (2 ^ (n / ρ)) ((C + β) * n) (C' * n) (C * n) (β * n)

def RatedCayleyRouting : Prop :=
  ∃ K : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (D : ℕ) (g : Fin D → Fin k → F2) (β ld : ℕ), 0 < D ∧ D ^ ν ≤ 2 ^ k ∧ D ≤ β ∧
    Submodule.span F2 (Set.range g) = ⊤ ∧ ld * D ≤ K * β ∧
    ∃ n₀ b : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∀ π : Equiv.Perm (Fin k → F2),
      NormalForm (X := (Fin k → F2) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (IsSignTensorNetworkContractionWire (P := (Fin k → F2) × Fin D) (fun p c => cond c (p.1 + g p.2) p.1) fun _ => ld * n)
        ((C + C' + b) * n) ((C + b) * n) (C' * n) (C * n) (b * n)

end AbcFoundations.Diagonal

/-! ## 4. Unification Definitions (`ModLe`, `NoModOrder`, and One-Way Spectral/Flat Interfaces) -/

namespace Unification

/-- A rational number `a` is dyadic of height at most `H` (transcribed from Eto Definition 4.1):
its reduced denominator divides `2 ^ H` and `|a| ≤ 2 ^ H`. -/
def IsDyadicHeight (H : ℕ) (a : ℚ) : Prop :=
  ∃ k : ℤ, a = (k : ℚ) / (2 : ℚ) ^ H ∧ |a| ≤ (2 : ℚ) ^ H

/-- The `n`-th tensor power `S^{\otimes n}` of a 4-leg integral tensor `S`. -/
def tensorPow {X : Fin 4 → Type} (S : (∀ v, X v) → ℤ) (n : ℕ)
    (x : ∀ v, Fin n → X v) : ℤ :=
  ∏ i : Fin n, S (fun v => x v i)

/-- OpenAI's two-error modular preorder `S ≤_M T` (Eto Definition 4.1) on 4-leg integral tensors:
for every `ε > 0` and integer `c ≥ 1`, there exist `K, N` such that for all `n ≥ N`,
`S^{\otimes n}` is approximated within entrywise real error `2 ^ (-c * n)` and congruence error
in `2 ^ (c * n) * ℤ` by a dyadic restriction of `⟨m⟩ ⊗ T^{\otimes n}` with `m ≤ 2 ^ (ε * n)`
and local matrix entries of dyadic height at most `K * n`. -/
def ModLe {X Y : Fin 4 → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℤ) (T : (∀ v, Y v) → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 1 ≤ c → ∃ K N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (M : ∀ v : Fin 4, (Fin n → X v) → Fin m → (Fin n → Y v) → ℚ)
      (G : (∀ v, Fin n → X v) → ℤ),
      (m : ℝ) ≤ 2 ^ (ε * n) ∧
      (∀ v x r y, IsDyadicHeight (K * n) (M v x r y)) ∧
      ∀ x, |(tensorPow S n x : ℚ) -
        (∑ r : Fin m, ∑ y : ∀ v, Fin n → Y v,
          (∏ v : Fin 4, M v (x v) r (y v)) * (tensorPow T n y : ℚ)) -
        (2 : ℚ) ^ (c * n) * G x| ≤ (2 : ℚ)⁻¹ ^ (c * n)

/-- The 4-leg crossing tensor `X_2 = EPR_2(0, 2) ⊗ EPR_2(1, 3)`. -/
def X2 (x : Fin 4 → Fin 2) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

/-- The first thin side-cycle tensor `T_1 = EPR_2(0, 1) ⊗ EPR_2(2, 3)`. -/
def T1 (x : Fin 4 → Fin 2) : ℤ :=
  if x 0 = x 1 ∧ x 2 = x 3 then 1 else 0

/-- The second thin side-cycle tensor `T_2 = EPR_2(1, 2) ⊗ EPR_2(3, 0)`. -/
def T2 (x : Fin 4 → Fin 2) : ℤ :=
  if x 1 = x 2 ∧ x 3 = x 0 then 1 else 0

/-- The `p`-th summand `T_1^{\otimes p} ⊗ T_2^{\otimes (b - p)}` inside `U_b`. -/
def cycleBlock (b : ℕ) (p : Fin (b + 1)) (y : Fin 4 → Fin b → Fin 2) : ℤ :=
  ∏ i : Fin b,
    if (i : ℕ) < (p : ℕ) then
      if y 0 i = y 1 i ∧ y 2 i = y 3 i then 1 else 0
    else
      if y 1 i = y 2 i ∧ y 3 i = y 0 i then 1 else 0

/-- The blocked 4-cycle supply `U_b = ⨁_{p = 0}^b T_1^{\otimes p} ⊗ T_2^{\otimes (b - p)}`. -/
def Ub (b : ℕ) (y : Fin 4 → Fin (b + 1) × (Fin b → Fin 2)) : ℤ :=
  if (y 0).1 = (y 1).1 ∧ (y 1).1 = (y 2).1 ∧ (y 2).1 = (y 3).1 then
    cycleBlock b (y 0).1 (fun v => (y v).2)
  else 0

/-- Existence of a block size `b ≥ 1` at which `X_2^{\otimes b} ≰_M U_b`. -/
def NoModOrder : Prop :=
  ∃ b : ℕ, 1 ≤ b ∧ ¬ ModLe (tensorPow X2 b) (Ub b)

/-- A 4-point modular spectral point (`ModLe`-monotone, multiplicative on tensor powers,
subadditive on the blocked cycle direct sum `U_b`). -/
structure ModSpectralPoint4 where
  val : ∀ {X : Fin 4 → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℤ) → ℝ
  nonneg : ∀ {X : Fin 4 → Type} [∀ v, Fintype (X v)] (S : (∀ v, X v) → ℤ), 0 ≤ val S
  mono : ∀ {X Y : Fin 4 → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℤ) (T : (∀ v, Y v) → ℤ), ModLe S T → val S ≤ val T
  mul_pow : ∀ {X : Fin 4 → Type} [∀ v, Fintype (X v)] (S : (∀ v, X v) → ℤ) (b : ℕ),
    val (tensorPow S b) = val S ^ b
  ub_le : ∀ b : ℕ, val (Ub b) ≤ ∑ p : Fin (b + 1), val T1 ^ (p : ℕ) * val T2 ^ (b - (p : ℕ))

/-- Existence of a 4-point modular spectral point separating `X_2` from `max(T_1, T_2)`. -/
def HasModSpec4 : Prop :=
  ∃ φ : ModSpectralPoint4, max (φ.val T1) (φ.val T2) < φ.val X2

/-- Interface capturing a modular flat evaluated on the unit square `y_□`
(where `F(X_2^{\otimes b}; y_□) = 4 b log 2` and `F(U_b; y_□) ≤ 2 √2 (b + log₂(b+1)) log 2`). -/
structure ModularFlatOnSquare where
  val : ∀ {X : Fin 4 → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℤ) → ℝ
  mono : ∀ {X Y : Fin 4 → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℤ) (T : (∀ v, Y v) → ℤ), ModLe S T → val S ≤ val T
  val_X2_pow : ∀ b : ℕ, val (tensorPow X2 b) = 4 * (b : ℝ) * Real.log 2
  val_Ub_le : ∀ b : ℕ,
    val (Ub b) ≤ 2 * Real.sqrt 2 * ((b : ℝ) + Real.logb 2 ((b : ℝ) + 1)) * Real.log 2

end Unification
