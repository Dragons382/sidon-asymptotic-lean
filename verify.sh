#!/bin/bash
# Sidon v002 — Erdős 30 variant isEquivalent_sqrt: h(N) ~ √N, full attempt, no sorry.
# Setup (first run only): PrimeNumberTheoremAnd at pinned commit 471f10c8 in its OWN folder
#   ~/.euclid/sidon/PrimeNumberTheoremAnd  (EuclidLean is not touched).
# Needs: git, elan. First run downloads Lean v4.36.0 + Mathlib cache (~5 GB disk) and
# compiles ~10 PNT files ONE AT A TIME (no parallel jobs). That part can take 10-40 min.
set -u
ROOT="$HOME/.euclid/sidon"
PNT="$ROOT/PrimeNumberTheoremAnd"
REV=471f10c8164d59ed782680c5cd5d884e632e43c9
GREEN=$'\e[32m'; RED=$'\e[31m'; YEL=$'\e[33m'; OFF=$'\e[0m'
T0=$(date +%s)
tmo() { local s=$1; shift; perl -e 'alarm shift; exec @ARGV' "$s" "$@"; }
step() {  # step <timeout-seconds> <label> <cmd...>
  local lim=$1 lab=$2; shift 2
  local s=$(date +%s)
  echo "== $lab"
  tmo "$lim" "$@"; local rc=$?
  local d=$(( $(date +%s) - s ))
  if [ $d -gt 120 ]; then echo "${YEL}note: '$lab' took ${d}s (over 2 min; first-run build cost)${OFF}"; fi
  if [ $rc -ne 0 ]; then echo "${RED}FAILED: $lab (exit $rc, ${d}s)${OFF}"; exit 1; fi
}
mkdir -p "$ROOT"
if [ ! -d "$PNT/.git" ]; then
  step 900 "clone PrimeNumberTheoremAnd" git clone https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git "$PNT"
fi
cd "$PNT" || exit 1
step 120 "checkout pinned commit" git -c advice.detachedHead=false checkout -q $REV
if [ ! -f "$ROOT/.pnt_built_$REV" ]; then
  echo "${YEL}First run: downloading Lean + Mathlib cache and building the PNT files. This takes a while; the Mac stays usable (one job at a time).${OFF}"
  step 3600 "mathlib cache" lake exe cache get
  for m in Architect \
           PrimeNumberTheoremAnd.Sobolev PrimeNumberTheoremAnd.Fourier PrimeNumberTheoremAnd.Defs \
           PrimeNumberTheoremAnd.Mathlib.Algebra.Notation.Support PrimeNumberTheoremAnd.SmoothExistence \
           PrimeNumberTheoremAnd.Mathlib.Analysis.Asymptotics.Asymptotics PrimeNumberTheoremAnd.Wiener \
           PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.Basic PrimeNumberTheoremAnd.Consequences; do
    step 3600 "build $m" env LEAN_NUM_THREADS=2 lake build "$m"
  done
  touch "$ROOT/.pnt_built_$REV"
fi
cat > "$PNT/Sidon30.lean" <<'EOF'
/-
  Erdős Problem 30, variant isEquivalent_sqrt:  h(N) ~ √N.
  Official definitions copied verbatim from formal-conjectures
  (FormalConjecturesForMathlib/Combinatorics/Basic.lean, ErdosProblems/30.lean).

  Route:
  * Upper:  window counting (Erdős–Turán): (k u)^2 ≤ (N+u)(k u + u^2)  ⇒  h N ≤ (1+c)√N eventually.
  * Lower:  Ruzsa's Sidon set {i mod p-1, g^i mod p} ⊆ ZMod (p(p-1))  ⇒  h (p(p-1)) ≥ p-1,
            plus `prime_between` (PrimeNumberTheoremAnd, from the Prime Number Theorem).
  * Assembly: the official asymptotic statement.
-/
import Mathlib
import PrimeNumberTheoremAnd.Consequences

open Filter Finset
open scoped Asymptotics

namespace E30

section Defs
variable {α : Type*} [AddCommMonoid α]

/-- (verbatim) -/
def IsSidon (A : Set α) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

instance (A : Finset α) [DecidableEq α] : Decidable (IsSidon (A : Set α)) := by
  refine decidable_of_iff (∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ?_
  rfl

/-- (verbatim) The maximum size of a Sidon set in the supplied `Finset`. -/
def maxSidonSubsetCard (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

end Defs

/-- (verbatim) Let h(N) be the maximum size of a Sidon set in {1, …, N}. -/
noncomputable abbrev h (N : ℕ) : ℕ := maxSidonSubsetCard (Finset.Icc 1 N)

/-! ## Basic facts about `h` -/

lemma card_le_h {N : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 N)
    (hS : IsSidon (B : Set ℕ)) : B.card ≤ h N := by
  show B.card ≤ ((Finset.Icc 1 N).powerset.filter
    fun B : Finset ℕ ↦ IsSidon (B : Set ℕ)).sup Finset.card
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hB, hS⟩)

lemma h_le {N M : ℕ}
    (hM : ∀ B ⊆ Finset.Icc 1 N, IsSidon (B : Set ℕ) → B.card ≤ M) : h N ≤ M := by
  show ((Finset.Icc 1 N).powerset.filter
    fun B : Finset ℕ ↦ IsSidon (B : Set ℕ)).sup Finset.card ≤ M
  refine Finset.sup_le fun B hB => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hB
  exact hM B (Finset.mem_powerset.1 h1) h2

/-! ## Upper bound: window counting -/

/-- Sum of squared fibre sizes = number of pairs in the same fibre. -/
lemma fiber_sq {γ β : Type*} [DecidableEq γ] [DecidableEq β] (S : Finset γ) (T : Finset β)
    (f : γ → β) (hf : ∀ x ∈ S, f x ∈ T) :
    ∑ n ∈ T, (S.filter (fun x => f x = n)).card ^ 2
      = ((S ×ˢ S).filter (fun q => f q.1 = f q.2)).card := by
  have hmaps : ((((S ×ˢ S).filter (fun q => f q.1 = f q.2)) : Finset (γ × γ)) : Set (γ × γ)).MapsTo
      (fun q : γ × γ => f q.1) (T : Set β) := by
    intro q hq
    have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
    exact Finset.mem_coe.2 (hf _ (Finset.mem_product.1 hq'.1).1)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sq, ← Finset.card_product]
  congr 1
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hp, hn⟩, hq, hn'⟩
    exact ⟨⟨⟨hp, hq⟩, hn.trans hn'.symm⟩, hn⟩
  · rintro ⟨⟨⟨hp, hq⟩, hpq⟩, hn⟩
    exact ⟨⟨hp, hn⟩, hq, by rw [← hpq]; exact hn⟩

/-- Erdős–Turán window inequality for a Sidon set in [1, N]. -/
lemma window_bound {N u : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hS : IsSidon (A : Set ℕ)) :
    (A.card * u) ^ 2 ≤ (N + u) * (A.card * u + u ^ 2) := by
  classical
  let S : Finset (ℕ × ℕ) := A ×ˢ Finset.range u
  let T : Finset ℕ := Finset.range (N + u)
  let f : ℕ × ℕ → ℕ := fun x => x.1 + x.2
  have hf : ∀ x ∈ S, f x ∈ T := by
    intro x hx
    have hx' := Finset.mem_product.1 hx
    have h1 := Finset.mem_Icc.1 (hA hx'.1)
    have h2 := Finset.mem_range.1 hx'.2
    exact Finset.mem_range.2 (by show x.1 + x.2 < N + u; omega)
  have hcardS : S.card = A.card * u := by
    show (A ×ˢ Finset.range u).card = A.card * u
    rw [Finset.card_product, Finset.card_range]
  have hsum : ∑ n ∈ T, (S.filter (fun x => f x = n)).card = A.card * u := by
    rw [← hcardS]
    exact (Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := T)
      (fun x hx => hf x hx)).symm
  have hsq := fiber_sq S T f hf
  let E := (S ×ˢ S).filter (fun q => f q.1 = f q.2)
  have hD : (E.filter (fun q => q.1.1 = q.2.1)).card ≤ A.card * u := by
    rw [← hcardS]
    apply Finset.card_le_card_of_injOn (fun q => q.1)
    · intro q hq
      have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      have hq'' := Finset.mem_filter.1 hq'.1
      exact Finset.mem_coe.2 (Finset.mem_product.1 hq''.1).1
    · intro q hq r hr hqr
      have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      have hr' := Finset.mem_filter.1 (Finset.mem_coe.1 hr)
      have hq'' := Finset.mem_filter.1 hq'.1
      have hr'' := Finset.mem_filter.1 hr'.1
      have e1 : q.1 = r.1 := hqr
      have hq3 : q.1.1 + q.1.2 = q.2.1 + q.2.2 := hq''.2
      have hr3 : r.1.1 + r.1.2 = r.2.1 + r.2.2 := hr''.2
      have hq4 : q.1.1 = q.2.1 := hq'.2
      have hr4 : r.1.1 = r.2.1 := hr'.2
      have e11 : q.1.1 = r.1.1 := congrArg Prod.fst e1
      have e12 : q.1.2 = r.1.2 := congrArg Prod.snd e1
      exact Prod.ext e1 (Prod.ext (by omega) (by omega))
  have hO : (E.filter (fun q => ¬ q.1.1 = q.2.1)).card ≤ u ^ 2 := by
    have hRR : (Finset.range u ×ˢ Finset.range u).card = u ^ 2 := by
      rw [Finset.card_product, Finset.card_range, sq]
    rw [← hRR]
    apply Finset.card_le_card_of_injOn (fun q => (q.1.2, q.2.2))
    · intro q hq
      have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      have hq'' := Finset.mem_filter.1 hq'.1
      have hq5 := Finset.mem_product.1 hq''.1
      exact Finset.mem_coe.2 (Finset.mem_product.2
        ⟨(Finset.mem_product.1 hq5.1).2, (Finset.mem_product.1 hq5.2).2⟩)
    · intro q hq r hr hqr
      have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      have hr' := Finset.mem_filter.1 (Finset.mem_coe.1 hr)
      have hq'' := Finset.mem_filter.1 hq'.1
      have hr'' := Finset.mem_filter.1 hr'.1
      have qa : q.1.1 ∈ A := (Finset.mem_product.1 (Finset.mem_product.1 hq''.1).1).1
      have qb : q.2.1 ∈ A := (Finset.mem_product.1 (Finset.mem_product.1 hq''.1).2).1
      have ra : r.1.1 ∈ A := (Finset.mem_product.1 (Finset.mem_product.1 hr''.1).1).1
      have rb : r.2.1 ∈ A := (Finset.mem_product.1 (Finset.mem_product.1 hr''.1).2).1
      have hq3 : q.1.1 + q.1.2 = q.2.1 + q.2.2 := hq''.2
      have hr3 : r.1.1 + r.1.2 = r.2.1 + r.2.2 := hr''.2
      have hq4 : ¬ q.1.1 = q.2.1 := hq'.2
      have hqr' : (q.1.2, q.2.2) = (r.1.2, r.2.2) := hqr
      have j1 : q.1.2 = r.1.2 := (Prod.mk.inj hqr').1
      have j2 : q.2.2 = r.2.2 := (Prod.mk.inj hqr').2
      have key : q.1.1 + r.2.1 = r.1.1 + q.2.1 := by omega
      rcases hS _ (Finset.mem_coe.2 qa) _ (Finset.mem_coe.2 ra) _ (Finset.mem_coe.2 rb) _
          (Finset.mem_coe.2 qb) key with ⟨k1, k2⟩ | ⟨k1, _⟩
      · exact Prod.ext (Prod.ext k1 j1) (Prod.ext k2.symm j2)
      · exact absurd k1 hq4
  have hsplit : (E.filter (fun q => q.1.1 = q.2.1)).card
      + (E.filter (fun q => ¬ q.1.1 = q.2.1)).card = E.card :=
    Finset.card_filter_add_card_filter_not _
  have hE : E.card ≤ A.card * u + u ^ 2 := by omega
  have hCS := sq_sum_le_card_mul_sum_sq (s := T)
    (f := fun n => (S.filter (fun x => f x = n)).card)
  have hTc : T.card = N + u := Finset.card_range _
  calc (A.card * u) ^ 2
      = (∑ n ∈ T, (S.filter (fun x => f x = n)).card) ^ 2 := by rw [hsum]
    _ ≤ T.card * ∑ n ∈ T, (S.filter (fun x => f x = n)).card ^ 2 := hCS
    _ = (N + u) * E.card := by rw [hTc, hsq]
    _ ≤ (N + u) * (A.card * u + u ^ 2) := Nat.mul_le_mul_left _ hE

/-- Pure real-number step of the upper bound. -/
lemma key_real {c M t k N : ℝ} (hc : 0 < c) (hM0 : 0 < M) (hMc : 2 ≤ M * c) (ht : 0 < t)
    (hk : 0 ≤ k) (hN : N ≤ t ^ 2 + 2 * t) (hT : (2 + M) * M + (1 + c) * (2 + M) ≤ t)
    (H : (k * (M * t)) ^ 2 ≤ (N + M * t) * (k * (M * t) + (M * t) ^ 2)) :
    k ≤ (1 + c) * t := by
  have hMt : 0 < M * t := mul_pos hM0 ht
  have H1 : k ^ 2 * (M * t) ≤ (N + M * t) * (k + M * t) := by
    have h2 : (M * t) * (k ^ 2 * (M * t)) ≤ (M * t) * ((N + M * t) * (k + M * t)) := by
      calc (M * t) * (k ^ 2 * (M * t)) = (k * (M * t)) ^ 2 := by ring
        _ ≤ (N + M * t) * (k * (M * t) + (M * t) ^ 2) := H
        _ = (M * t) * ((N + M * t) * (k + M * t)) := by ring
    exact le_of_mul_le_mul_left h2 hMt
  have H2 : k ^ 2 * (M * t) ≤ (t ^ 2 + 2 * t + M * t) * (k + M * t) :=
    le_trans H1 (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hk, hMt]))
  by_contra hcon
  push_neg at hcon
  have hkpos : 0 < k := lt_of_le_of_lt (mul_nonneg (by linarith) ht.le) hcon
  have H3 : k ^ 2 * M ≤ (t + 2 + M) * (k + M * t) := by
    have h4 : t * (k ^ 2 * M) ≤ t * ((t + 2 + M) * (k + M * t)) := by
      calc t * (k ^ 2 * M) = k ^ 2 * (M * t) := by ring
        _ ≤ (t ^ 2 + 2 * t + M * t) * (k + M * t) := H2
        _ = t * ((t + 2 + M) * (k + M * t)) := by ring
    exact le_of_mul_le_mul_left h4 ht
  have H4 : M * k * ((1 + c) * t) < M * k * k :=
    mul_lt_mul_of_pos_left hcon (mul_pos hM0 hkpos)
  have H5 : k * (M * (1 + c) * t - (t + 2 + M)) < (t + 2 + M) * M * t := by
    nlinarith [H3, H4]
  have ht2 : 2 + M ≤ t := by nlinarith [hT, mul_pos hM0 hM0, mul_pos hc hM0]
  have hMct : 2 * t ≤ M * c * t := mul_le_mul_of_nonneg_right hMc ht.le
  have hC : 0 ≤ M * (1 + c) * t - (t + 2 + M) := by nlinarith [hMct, ht2, hMt]
  have H6 : (1 + c) * t * (M * (1 + c) * t - (t + 2 + M))
      ≤ k * (M * (1 + c) * t - (t + 2 + M)) := mul_le_mul_of_nonneg_right hcon.le hC
  have H7 : (1 + c) * t * (M * (1 + c) * t - (t + 2 + M)) < (t + 2 + M) * M * t :=
    lt_of_le_of_lt H6 H5
  have H8 : (1 + c) * (M * (1 + c) * t - (t + 2 + M)) < (t + 2 + M) * M := by
    have h9 : t * ((1 + c) * (M * (1 + c) * t - (t + 2 + M))) < t * ((t + 2 + M) * M) := by
      calc t * ((1 + c) * (M * (1 + c) * t - (t + 2 + M)))
          = (1 + c) * t * (M * (1 + c) * t - (t + 2 + M)) := by ring
        _ < (t + 2 + M) * M * t := H7
        _ = t * ((t + 2 + M) * M) := by ring
    exact lt_of_mul_lt_mul_left h9 ht.le
  have H9 : t * (M * (1 + c) ^ 2 - (1 + c) - M) < (2 + M) * M + (1 + c) * (2 + M) := by
    nlinarith [H8]
  have hMcc : 2 * c ≤ M * c * c := mul_le_mul_of_nonneg_right hMc hc.le
  have H10 : 1 ≤ M * (1 + c) ^ 2 - (1 + c) - M := by nlinarith [hMc, hMcc]
  have H11 : t ≤ t * (M * (1 + c) ^ 2 - (1 + c) - M) := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.2 H10)]
  linarith [H9, H11, hT]

lemma upper_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (h N : ℝ) ≤ (1 + c) * Real.sqrt N := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌈2 / c⌉₊ + 1 := ⟨_, rfl⟩
  have hM0 : (0 : ℝ) < M := by rw [hMdef]; positivity
  have hMc : 2 ≤ (M : ℝ) * c := by
    have h1 : 2 / c ≤ (M : ℝ) := by
      rw [hMdef]; push_cast
      linarith [Nat.le_ceil (2 / c)]
    calc (2 : ℝ) = 2 / c * c := (div_mul_cancel₀ (2 : ℝ) hc.ne').symm
      _ ≤ (M : ℝ) * c := mul_le_mul_of_nonneg_right h1 hc.le
  obtain ⟨T0, hT0def⟩ : ∃ T0 : ℝ, T0 = (2 + (M : ℝ)) * M + (1 + c) * (2 + M) := ⟨_, rfl⟩
  have hT0 : 0 < T0 := by rw [hT0def]; nlinarith [mul_pos hM0 hM0, mul_pos hc hM0]
  rw [Filter.eventually_atTop]
  refine ⟨⌈T0⌉₊ ^ 2 + 1, fun N hN => ?_⟩
  have htT : ⌈T0⌉₊ ≤ Nat.sqrt N :=
    Nat.le_sqrt.2 (by rw [← pow_two]; exact le_trans (Nat.le_succ _) hN)
  have htR : T0 ≤ (Nat.sqrt N : ℝ) := le_trans (Nat.le_ceil T0) (by exact_mod_cast htT)
  have ht0 : (0 : ℝ) < (Nat.sqrt N : ℝ) := lt_of_lt_of_le hT0 htR
  have hNt : N ≤ Nat.sqrt N ^ 2 + 2 * Nat.sqrt N := by
    have h1 : N < Nat.sqrt N ^ 2 + 2 * Nat.sqrt N + 1 := by
      calc N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
        _ = Nat.sqrt N ^ 2 + 2 * Nat.sqrt N + 1 := by ring
    exact Nat.lt_succ_iff.1 h1
  have hNtR : (N : ℝ) ≤ (Nat.sqrt N : ℝ) ^ 2 + 2 * (Nat.sqrt N : ℝ) := by exact_mod_cast hNt
  have hc1 : (0 : ℝ) ≤ (1 + c) * (Nat.sqrt N : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hfloor : h N ≤ ⌊(1 + c) * (Nat.sqrt N : ℝ)⌋₊ := by
    apply h_le
    intro B hB hS
    apply Nat.le_floor
    have hW := window_bound (u := M * Nat.sqrt N) hB hS
    have hWR : ((B.card : ℝ) * ((M : ℝ) * (Nat.sqrt N : ℝ))) ^ 2
        ≤ ((N : ℝ) + (M : ℝ) * (Nat.sqrt N : ℝ))
          * ((B.card : ℝ) * ((M : ℝ) * (Nat.sqrt N : ℝ)) + ((M : ℝ) * (Nat.sqrt N : ℝ)) ^ 2) := by
      exact_mod_cast hW
    exact key_real hc hM0 hMc ht0 (Nat.cast_nonneg _) hNtR (by rw [← hT0def]; exact htR) hWR
  calc (h N : ℝ) ≤ (⌊(1 + c) * (Nat.sqrt N : ℝ)⌋₊ : ℝ) := by exact_mod_cast hfloor
    _ ≤ (1 + c) * (Nat.sqrt N : ℝ) := Nat.floor_le hc1
    _ ≤ (1 + c) * Real.sqrt N :=
        mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by linarith)

/-! ## Lower bound: Ruzsa's construction -/

lemma pair_eq {F : Type*} [Field F] {u v s w : F} (h1 : u + v = s + w) (h2 : u * v = s * w) :
    (u = s ∧ v = w) ∨ (u = w ∧ v = s) := by
  have h3 : (u - s) * (u - w) = 0 := by linear_combination u * h1 - h2
  rcases mul_eq_zero.1 h3 with h | h
  · have hus : u = s := sub_eq_zero.1 h
    exact Or.inl ⟨hus, by linear_combination h1 - hus⟩
  · have huw : u = w := sub_eq_zero.1 h
    exact Or.inr ⟨huw, by linear_combination h1 - huw⟩

/-- Ruzsa: for a prime p, h (p (p-1)) ≥ p - 1 (and so for every N ≥ p (p-1)). -/
lemma ruzsa_le {p N : ℕ} (hp : p.Prime) (hN : p * (p - 1) ≤ N) : p - 1 ≤ h N := by
  classical
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have cop : Nat.Coprime p (p - 1) :=
    (Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)
  haveI : NeZero (p * (p - 1)) := ⟨Nat.mul_ne_zero hp.ne_zero (by omega)⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let e := ZMod.chineseRemainder cop
  let x : ℕ → ZMod (p * (p - 1)) := fun i =>
    e.symm (((g ^ i : (ZMod p)ˣ) : ZMod p), (i : ZMod (p - 1)))
  let a : ℕ → ℕ := fun i => (x i).val + 1
  have hex : ∀ i, e (x i) = (((g ^ i : (ZMod p)ˣ) : ZMod p), (i : ZMod (p - 1))) :=
    fun i => e.apply_symm_apply _
  have hidx : ∀ i j, i < p - 1 → j < p - 1 → i ≡ j [MOD p - 1] → i = j := by
    intro i j hi hj hij
    unfold Nat.ModEq at hij
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
  have hpow : ∀ i j, i < p - 1 → j < p - 1 →
      ((g ^ i : (ZMod p)ˣ) : ZMod p) = ((g ^ j : (ZMod p)ˣ) : ZMod p) → i = j := by
    intro i j hi hj hij
    have h1 : g ^ i = g ^ j := Units.ext hij
    rw [pow_eq_pow_iff_modEq, hord] at h1
    exact hidx i j hi hj h1
  have hval : ∀ z : ZMod (p * (p - 1)), ((z.val : ℕ) : ZMod (p * (p - 1))) = z :=
    fun z => ZMod.natCast_zmod_val z
  have hinj : Set.InjOn a ((Finset.range (p - 1) : Finset ℕ) : Set ℕ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    have hij' : (x i).val + 1 = (x j).val + 1 := hij
    have h1 : x i = x j := ZMod.val_injective _ (by omega)
    have h2 : (e (x i)).1 = (e (x j)).1 := by rw [h1]
    rw [hex, hex] at h2
    exact hpow i j hi' hj' h2
  have hcard : ((Finset.range (p - 1)).image a).card = p - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : (Finset.range (p - 1)).image a ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    have hlt : (x i).val < N := lt_of_lt_of_le (ZMod.val_lt (x i)) hN
    exact Finset.mem_Icc.2 ⟨by show 1 ≤ (x i).val + 1; omega,
      by show (x i).val + 1 ≤ N; omega⟩
  have hS : IsSidon (((Finset.range (p - 1)).image a : Finset ℕ) : Set ℕ) := by
    intro y1 hy1 y2 hy2 y3 hy3 y4 hy4 hsum
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy1)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy2)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy3)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy4)
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_range.1 hj
    have hk' := Finset.mem_range.1 hk
    have hl' := Finset.mem_range.1 hl
    have hsum' : (x i).val + 1 + ((x k).val + 1) = (x j).val + 1 + ((x l).val + 1) := hsum
    have hv : (x i).val + (x k).val = (x j).val + (x l).val := by omega
    have hz : x i + x k = x j + x l := by
      have h0 := congrArg (fun n : ℕ => (n : ZMod (p * (p - 1)))) hv
      simp only [Nat.cast_add, hval] at h0
      exact h0
    have he : e (x i + x k) = e (x j + x l) := by rw [hz]
    rw [map_add, map_add, hex, hex, hex, hex] at he
    have h1 : ((g ^ i : (ZMod p)ˣ) : ZMod p) + ((g ^ k : (ZMod p)ˣ) : ZMod p)
        = ((g ^ j : (ZMod p)ˣ) : ZMod p) + ((g ^ l : (ZMod p)ˣ) : ZMod p) :=
      congrArg Prod.fst he
    have h2 : (i : ZMod (p - 1)) + (k : ZMod (p - 1)) = (j : ZMod (p - 1)) + (l : ZMod (p - 1)) :=
      congrArg Prod.snd he
    have h2' : i + k ≡ j + l [MOD p - 1] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact h2)
    have h3 : g ^ (i + k) = g ^ (j + l) := by
      rw [pow_eq_pow_iff_modEq, hord]; exact h2'
    have h4 : ((g ^ i : (ZMod p)ˣ) : ZMod p) * ((g ^ k : (ZMod p)ˣ) : ZMod p)
        = ((g ^ j : (ZMod p)ˣ) : ZMod p) * ((g ^ l : (ZMod p)ˣ) : ZMod p) := by
      rw [← Units.val_mul, ← Units.val_mul, ← pow_add, ← pow_add, h3]
    rcases pair_eq h1 h4 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · obtain rfl := hpow i j hi' hj' e1
      obtain rfl := hpow k l hk' hl' e2
      exact Or.inl ⟨rfl, rfl⟩
    · obtain rfl := hpow i l hi' hl' e1
      obtain rfl := hpow k j hk' hj' e2
      exact Or.inr ⟨rfl, rfl⟩
  have := card_le_h hsub hS
  rwa [hcard] at this

/-- Lower bound from Ruzsa + primes in short intervals (Prime Number Theorem). -/
lemma lower_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (1 - c) * Real.sqrt N ≤ h N := by
  rcases le_or_gt 1 c with hc1 | hc1
  · filter_upwards with N
    nlinarith [Real.sqrt_nonneg (N : ℝ), (Nat.cast_nonneg (h N) : (0 : ℝ) ≤ h N)]
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (prime_between hc)
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = max ((1 + c) * X) ((1 + c) / c ^ 2) := ⟨_, rfl⟩
  rw [Filter.eventually_atTop]
  refine ⟨⌈Y⌉₊ ^ 2, fun N hN => ?_⟩
  have hc1' : (0 : ℝ) < 1 + c := by linarith
  have hc1ne : (1 + c : ℝ) ≠ 0 := hc1'.ne'
  have hYc : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have hsq : (⌈Y⌉₊ : ℝ) ≤ Real.sqrt N := by
    have h1 : ((⌈Y⌉₊ : ℝ)) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
    calc (⌈Y⌉₊ : ℝ) = Real.sqrt (((⌈Y⌉₊ : ℝ)) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h1
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt N := ⟨_, rfl⟩
  rw [← hsdef] at hsq ⊢
  have hY1 : (1 + c) * X ≤ Y := by rw [hYdef]; exact le_max_left _ _
  have hY2 : (1 + c) / c ^ 2 ≤ Y := by rw [hYdef]; exact le_max_right _ _
  have hs1 : (1 + c) * X ≤ s := le_trans hY1 (le_trans hYc hsq)
  have hs2 : (1 + c) / c ^ 2 ≤ s := le_trans hY2 (le_trans hYc hsq)
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = s / (1 + c) := ⟨_, rfl⟩
  have hsx : s = (1 + c) * x := by
    rw [hxdef]; exact (mul_div_cancel₀ s hc1ne).symm
  have hx : X ≤ x := by
    rw [hxdef, le_div_iff₀ hc1']; linarith
  obtain ⟨p, hp, hp1, hp2⟩ := hX x hx
  have hp2' : (p : ℝ) < s := by rw [hsx]; exact hp2
  have hpp : p * (p - 1) ≤ N := by
    have hps : (p : ℝ) * p < N := by
      have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have h5 := mul_self_lt_mul_self h0 hp2'
      rwa [hsdef, Real.mul_self_sqrt (Nat.cast_nonneg _)] at h5
    have h6 : p * p < N := by exact_mod_cast hps
    calc p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
      _ ≤ N := h6.le
  have hlow := ruzsa_le hp hpp
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hlow' : (p : ℝ) - 1 ≤ h N := by
    rw [← hcast]; exact_mod_cast hlow
  have hcs : 1 + c ≤ s * c ^ 2 := (div_le_iff₀ (pow_pos hc 2)).1 hs2
  have h3 : 1 ≤ c ^ 2 * x := by
    have h7 : (1 + c) * 1 ≤ (1 + c) * (c ^ 2 * x) := by
      calc (1 + c) * 1 = 1 + c := by ring
        _ ≤ s * c ^ 2 := hcs
        _ = (1 + c) * (c ^ 2 * x) := by rw [hsx]; ring
    exact le_of_mul_le_mul_left h7 hc1'
  calc (1 - c) * s = (1 - c) * ((1 + c) * x) := by rw [hsx]
    _ = x - c ^ 2 * x := by ring
    _ ≤ x - 1 := by linarith
    _ ≤ (p : ℝ) - 1 := by linarith
    _ ≤ (h N : ℝ) := hlow'

/-! ## The official statements -/

/-- (official, verbatim) Singer's construction: h(N) ≥ (1 - o(1)) √N. -/
theorem erdos_30_variants_singer :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, (1 - ε) * (N : ℝ).sqrt ≤ h N :=
  fun _ hε => lower_eventually hε

/-- (official, verbatim) h(N) ~ √N. -/
theorem erdos_30_variants_isEquivalent_sqrt :
    (fun N => (h N : ℝ)) ~[atTop] fun N => (N : ℝ).sqrt := by
  first
    | rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
    | (unfold Asymptotics.IsEquivalent; rw [Asymptotics.isLittleO_iff])
  intro c hc
  filter_upwards [upper_eventually hc, lower_eventually hc] with N hu hl
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_le_iff]
  constructor <;> linarith

end E30

#print axioms E30.erdos_30_variants_singer
#print axioms E30.erdos_30_variants_isEquivalent_sqrt
EOF
echo "== checking Sidon30.lean (limit 300 s, -M 6144)"
S=$(date +%s)
OUT=$(tmo 300 lake env lean -M 6144 Sidon30.lean 2>&1); RC=$?
D=$(( $(date +%s) - S ))
echo "$OUT" > "$ROOT/sidon_v002_output.txt"
echo "$OUT" | grep -E "error|axioms" | head -40
ERR=$(echo "$OUT" | grep -c "error")
if [ $RC -eq 0 ] && [ "$ERR" -eq 0 ] && ! echo "$OUT" | grep -q sorryAx; then
  echo "${GREEN}GREEN: h(N) ~ √N checked by Lean (${D}s). Axioms above should be propext, Classical.choice, Quot.sound only.${OFF}"
else
  echo "${RED}RED: $ERR error line(s), exit $RC (${D}s). Full output: ~/.euclid/sidon/sidon_v002_output.txt${OFF}"
  echo "Paste the lines above back to me."
fi
echo "total time: $(( $(date +%s) - T0 ))s"
