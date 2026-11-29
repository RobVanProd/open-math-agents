import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Rob257Next607

def core : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967}

def avoid223 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid223_spec : ∀ r ∈ avoid223, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r ≤ 5056 ∧ (r < 223 ∨ r ∉ core ∨ r ∈ (∅ : Finset ℕ)) := by
  simp only [avoid223, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core]

#print axioms avoid223_spec

private lemma guard223_block0 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block0 : ∀ u : Fin 64,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), ¬ r ∣ 223 * (0 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block0

private lemma guard223_block1 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block1 : ∀ u : Fin 64,
    (64 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ), ¬ r ∣ 223 * (64 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (64 + (u : ℕ)) →
    64 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block1

private lemma guard223_block2 : ({3, 5, 7, 11, 17, 19, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block2 : ∀ u : Fin 64,
    (128 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 19, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ), ¬ r ∣ 223 * (128 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (128 + (u : ℕ)) →
    128 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block2

private lemma guard223_block3 : ({3, 5, 7, 11, 13, 29, 31, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block3 : ∀ u : Fin 64,
    (192 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 29, 31, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ), ¬ r ∣ 223 * (192 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (192 + (u : ℕ)) →
    192 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block3

private lemma guard223_block4 : ({3, 5, 7, 11, 17, 19, 37, 67, 71, 73, 79, 131, 137, 139, 149, 151, 157} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block4 : ∀ u : Fin 64,
    (256 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 19, 37, 67, 71, 73, 79, 131, 137, 139, 149, 151, 157} : Finset ℕ), ¬ r ∣ 223 * (256 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (256 + (u : ℕ)) →
    256 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block4

private lemma guard223_block5 : ({3, 5, 7, 11, 13, 23, 41, 43, 47, 83, 89, 163, 167, 173, 179, 181, 191} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block5 : ∀ u : Fin 64,
    (320 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 23, 41, 43, 47, 83, 89, 163, 167, 173, 179, 181, 191} : Finset ℕ), ¬ r ∣ 223 * (320 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (320 + (u : ℕ)) →
    320 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block5

private lemma guard223_block6 : ({3, 5, 7, 11, 13, 53, 97, 101, 103, 107, 109, 193, 197, 199, 211} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block6 : ∀ u : Fin 64,
    (384 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 53, 97, 101, 103, 107, 109, 193, 197, 199, 211} : Finset ℕ), ¬ r ∣ 223 * (384 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (384 + (u : ℕ)) →
    384 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block6

private lemma guard223_block7 : ({3, 5, 7, 11, 13, 29, 31, 59, 61, 113, 127, 227, 229, 233, 239, 241, 251} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block7 : ∀ u : Fin 64,
    (448 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 29, 31, 59, 61, 113, 127, 227, 229, 233, 239, 241, 251} : Finset ℕ), ¬ r ∣ 223 * (448 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (448 + (u : ℕ)) →
    448 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block7

private lemma guard223_block8 : ({3, 5, 7, 11, 17, 67, 71, 131, 137, 139, 263, 269, 271, 277, 281, 283} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block8 : ∀ u : Fin 64,
    (512 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 67, 71, 131, 137, 139, 263, 269, 271, 277, 281, 283} : Finset ℕ), ¬ r ∣ 223 * (512 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (512 + (u : ℕ)) →
    512 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block8

private lemma guard223_block9 : ({3, 5, 7, 11, 13, 17, 19, 37, 73, 79, 149, 151, 157, 293, 307, 311, 313, 317} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block9 : ∀ u : Fin 64,
    (576 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 37, 73, 79, 149, 151, 157, 293, 307, 311, 313, 317} : Finset ℕ), ¬ r ∣ 223 * (576 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (576 + (u : ℕ)) →
    576 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block9

private lemma guard223_block10 : ({3, 5, 7, 11, 13, 17, 41, 43, 83, 163, 167, 173, 331, 337, 347, 349} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block10 : ∀ u : Fin 64,
    (640 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 41, 43, 83, 163, 167, 173, 331, 337, 347, 349} : Finset ℕ), ¬ r ∣ 223 * (640 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (640 + (u : ℕ)) →
    640 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block10

private lemma guard223_block11 : ({3, 5, 7, 11, 13, 19, 23, 47, 89, 179, 181, 191, 353, 359, 367, 373, 379, 383} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block11 : ∀ u : Fin 64,
    (704 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 19, 23, 47, 89, 179, 181, 191, 353, 359, 367, 373, 379, 383} : Finset ℕ), ¬ r ∣ 223 * (704 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (704 + (u : ℕ)) →
    704 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block11

private lemma guard223_block12 : ({3, 5, 7, 11, 13, 17, 97, 101, 103, 193, 197, 199, 389, 397, 401, 409} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block12 : ∀ u : Fin 64,
    (768 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 97, 101, 103, 193, 197, 199, 389, 397, 401, 409} : Finset ℕ), ¬ r ∣ 223 * (768 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (768 + (u : ℕ)) →
    768 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block12

private lemma guard223_block13 : ({3, 5, 7, 11, 13, 19, 53, 107, 109, 211, 419, 421, 431, 433, 439, 443} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block13 : ∀ u : Fin 64,
    (832 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 19, 53, 107, 109, 211, 419, 421, 431, 433, 439, 443} : Finset ℕ), ¬ r ∣ 223 * (832 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (832 + (u : ℕ)) →
    832 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block13

private lemma guard223_block14 : ({7} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block14 : ∀ u : Fin 1,
    (896 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({7} : Finset ℕ), ¬ r ∣ 223 * (896 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (896 + (u : ℕ)) →
    896 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

#print axioms classify223_block14

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223 : ∀ t : Fin 897, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid223, ¬ r ∣ 223 * (t : ℕ)) →
    ¬ 223 * 223 ∣ 223 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  intro t heven ha hs
  by_cases h0 : (t : ℕ) < 64
  · have hu : (t : ℕ) - 0 < 64 := by omega
    have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
    have h := classify223_block0 ⟨(t : ℕ) - 0, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block0 hr)) hs
  by_cases h1 : (t : ℕ) < 128
  · have hu : (t : ℕ) - 64 < 64 := by omega
    have heq : 64 + ((t : ℕ) - 64) = (t : ℕ) := by omega
    have h := classify223_block1 ⟨(t : ℕ) - 64, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block1 hr)) hs
  by_cases h2 : (t : ℕ) < 192
  · have hu : (t : ℕ) - 128 < 64 := by omega
    have heq : 128 + ((t : ℕ) - 128) = (t : ℕ) := by omega
    have h := classify223_block2 ⟨(t : ℕ) - 128, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block2 hr)) hs
  by_cases h3 : (t : ℕ) < 256
  · have hu : (t : ℕ) - 192 < 64 := by omega
    have heq : 192 + ((t : ℕ) - 192) = (t : ℕ) := by omega
    have h := classify223_block3 ⟨(t : ℕ) - 192, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block3 hr)) hs
  by_cases h4 : (t : ℕ) < 320
  · have hu : (t : ℕ) - 256 < 64 := by omega
    have heq : 256 + ((t : ℕ) - 256) = (t : ℕ) := by omega
    have h := classify223_block4 ⟨(t : ℕ) - 256, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block4 hr)) hs
  by_cases h5 : (t : ℕ) < 384
  · have hu : (t : ℕ) - 320 < 64 := by omega
    have heq : 320 + ((t : ℕ) - 320) = (t : ℕ) := by omega
    have h := classify223_block5 ⟨(t : ℕ) - 320, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block5 hr)) hs
  by_cases h6 : (t : ℕ) < 448
  · have hu : (t : ℕ) - 384 < 64 := by omega
    have heq : 384 + ((t : ℕ) - 384) = (t : ℕ) := by omega
    have h := classify223_block6 ⟨(t : ℕ) - 384, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block6 hr)) hs
  by_cases h7 : (t : ℕ) < 512
  · have hu : (t : ℕ) - 448 < 64 := by omega
    have heq : 448 + ((t : ℕ) - 448) = (t : ℕ) := by omega
    have h := classify223_block7 ⟨(t : ℕ) - 448, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block7 hr)) hs
  by_cases h8 : (t : ℕ) < 576
  · have hu : (t : ℕ) - 512 < 64 := by omega
    have heq : 512 + ((t : ℕ) - 512) = (t : ℕ) := by omega
    have h := classify223_block8 ⟨(t : ℕ) - 512, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block8 hr)) hs
  by_cases h9 : (t : ℕ) < 640
  · have hu : (t : ℕ) - 576 < 64 := by omega
    have heq : 576 + ((t : ℕ) - 576) = (t : ℕ) := by omega
    have h := classify223_block9 ⟨(t : ℕ) - 576, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block9 hr)) hs
  by_cases h10 : (t : ℕ) < 704
  · have hu : (t : ℕ) - 640 < 64 := by omega
    have heq : 640 + ((t : ℕ) - 640) = (t : ℕ) := by omega
    have h := classify223_block10 ⟨(t : ℕ) - 640, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block10 hr)) hs
  by_cases h11 : (t : ℕ) < 768
  · have hu : (t : ℕ) - 704 < 64 := by omega
    have heq : 704 + ((t : ℕ) - 704) = (t : ℕ) := by omega
    have h := classify223_block11 ⟨(t : ℕ) - 704, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block11 hr)) hs
  by_cases h12 : (t : ℕ) < 832
  · have hu : (t : ℕ) - 768 < 64 := by omega
    have heq : 768 + ((t : ℕ) - 768) = (t : ℕ) := by omega
    have h := classify223_block12 ⟨(t : ℕ) - 768, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block12 hr)) hs
  by_cases h13 : (t : ℕ) < 896
  · have hu : (t : ℕ) - 832 < 64 := by omega
    have heq : 832 + ((t : ℕ) - 832) = (t : ℕ) := by omega
    have h := classify223_block13 ⟨(t : ℕ) - 832, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block13 hr)) hs
  have hu : (t : ℕ) - 896 < 1 := by omega
  have heq : 896 + ((t : ℕ) - 896) = (t : ℕ) := by omega
  have h := classify223_block14 ⟨(t : ℕ) - 896, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard223_block14 hr)) hs

#print axioms classify223

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table223 : ∀ t : Fin 897,
    (∀ r ∈ avoid223, ¬ r ∣ 223 * (t : ℕ)) →
    ¬ 223 * 223 ∣ 223 * (t : ℕ) →
    (223 * (t : ℕ) - 1).Prime →
    223 * (t : ℕ) - 1 ∈ ({1783} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify223 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

#print axioms table223

def avoid3967 : Finset ℕ := {3, 5, 7, 11, 13}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid3967_spec : ∀ r ∈ avoid3967, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 3967 := by
  simp only [avoid3967, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core]

#print axioms avoid3967_spec

private lemma guard3967_block0 : ({3, 5, 7, 11, 13} : Finset ℕ) ⊆ avoid3967 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify3967_block0 : ∀ u : Fin 32,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13} : Finset ℕ), ¬ r ∣ 3967 * (0 + (u : ℕ))) →
    ¬ 3967 * 3967 ∣ 3967 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16} : Finset ℕ) := by
  decide +kernel

#print axioms classify3967_block0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify3967 : ∀ t : Fin 32, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid3967, ¬ r ∣ 3967 * (t : ℕ)) →
    ¬ 3967 * 3967 ∣ 3967 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 32 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify3967_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard3967_block0 hr)) hs

#print axioms classify3967

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table3967 : ∀ t : Fin 32,
    (∀ r ∈ avoid3967, ¬ r ∣ 3967 * (t : ℕ)) →
    ¬ 3967 * 3967 ∣ 3967 * (t : ℕ) →
    (3967 * (t : ℕ) - 1).Prime →
    3967 * (t : ℕ) - 1 ∈ ({7933} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify3967 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

#print axioms table3967

def avoid607 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid607_spec : ∀ r ∈ avoid607, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 607 := by
  simp only [avoid607, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core]

#print axioms avoid607_spec

private lemma guard607_block0 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ avoid607 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify607_block0 : ∀ u : Fin 64,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), ¬ r ∣ 607 * (0 + (u : ℕ))) →
    ¬ 607 * 607 ∣ 607 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16, 32} : Finset ℕ) := by
  decide +kernel

#print axioms classify607_block0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify607 : ∀ t : Fin 64, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid607, ¬ r ∣ 607 * (t : ℕ)) →
    ¬ 607 * 607 ∣ 607 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16, 32} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 64 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify607_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard607_block0 hr)) hs

#print axioms classify607

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table607 : ∀ t : Fin 64,
    (∀ r ∈ avoid607, ¬ r ∣ 607 * (t : ℕ)) →
    ¬ 607 * 607 ∣ 607 * (t : ℕ) →
    (607 * (t : ℕ) - 1).Prime →
    607 * (t : ℕ) - 1 ∈ ({1213, 19423} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify607 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

#print axioms table607

def avoid19423 : Finset ℕ := {3}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid19423_spec : ∀ r ∈ avoid19423, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 19423 := by
  simp only [avoid19423, Finset.mem_singleton, forall_eq]
  norm_num [core]

#print axioms avoid19423_spec

private lemma guard19423_block0 : ({3} : Finset ℕ) ⊆ avoid19423 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify19423_block0 : ∀ u : Fin 8,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ 19423 * (0 + (u : ℕ))) →
    ¬ 19423 * 19423 ∣ 19423 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4} : Finset ℕ) := by
  decide +kernel

#print axioms classify19423_block0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify19423 : ∀ t : Fin 8, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid19423, ¬ r ∣ 19423 * (t : ℕ)) →
    ¬ 19423 * 19423 ∣ 19423 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 8 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify19423_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard19423_block0 hr)) hs

#print axioms classify19423

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table19423 : ∀ t : Fin 8,
    (∀ r ∈ avoid19423, ¬ r ∣ 19423 * (t : ℕ)) →
    ¬ 19423 * 19423 ∣ 19423 * (t : ℕ) →
    (19423 * (t : ℕ) - 1).Prime →
    19423 * (t : ℕ) - 1 ∈ (∅ : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify19423 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht
  all_goals norm_num [ht] at hp


#print axioms table19423
end OMA.Rob257Next607
