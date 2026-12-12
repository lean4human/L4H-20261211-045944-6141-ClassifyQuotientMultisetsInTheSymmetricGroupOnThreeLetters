import Target

/-!
Classification of quotient-realizable multisets of size six in `S₃`.

Encode `S₃` as `Fin 6` through `qe = [1, r, r⁻¹, (12), (13), (23)]` with `r = (12)(23)`,
and record its multiplication and inversion tables (`qMul`, `qInv`, checked against `qe`).
If `b` and `c` enumerate `S₃`, then reindexing by `b` turns `{b i * (c i)⁻¹}` into
`{x * (τ x)⁻¹}` for the permutation `τ = c ∘ b⁻¹`, that is, into `qList σ` for a
permutation `σ` of `Fin 6`.

* Realizable implies listed: `qAllListed` checks all `720` permutations `σ` by kernel
  computation.
* Listed implies realizable: a listed profile fixes the six counts up to the allowed
  rearrangements (`qPerm3`); `qWitOk` checks that the table `qWitTable` gives, for each
  of them, a permutation with exactly those counts.
-/

def qe : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1 * Equiv.swap 1 2, (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹,
    Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2]

def qMul : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4],
    ![3, 5, 4, 0, 2, 1], ![4, 3, 5, 1, 0, 2], ![5, 4, 3, 2, 1, 0]]

def qInv : Fin 6 → Fin 6 := ![0, 2, 1, 3, 4, 5]

theorem qe_mul : ∀ i j : Fin 6, qe (qMul i j) = qe i * qe j := by decide

theorem qe_inv : ∀ i : Fin 6, qe (qInv i) = (qe i)⁻¹ := by decide

theorem qe_inj : Function.Injective qe := by decide

theorem qe_surj : Function.Surjective qe := by decide

def qProfiles : List (List ℕ × List ℕ) :=
  [([6, 0, 0], [0, 0, 0]),
   ([4, 1, 1], [0, 0, 0]),
   ([3, 3, 0], [0, 0, 0]),
   ([2, 2, 2], [0, 0, 0]),
   ([4, 0, 0], [2, 0, 0]),
   ([3, 1, 0], [1, 1, 0]),
   ([2, 2, 0], [2, 0, 0]),
   ([2, 2, 0], [1, 1, 0]),
   ([2, 1, 1], [2, 0, 0]),
   ([2, 1, 1], [1, 1, 0])]

abbrev qListed (ev od : List ℕ) : Prop :=
  ∃ profile ∈ qProfiles,
    (List.Perm ev profile.1 ∧ List.Perm od profile.2) ∨
    (List.Perm ev profile.2 ∧ List.Perm od profile.1)

def qList (w : Fin 6 → Fin 6) : List (Fin 6) :=
  (List.finRange 6).map (fun i => qMul i (qInv (w i)))

def qCnt (w : Fin 6 → Fin 6) : List ℕ :=
  [(qList w).count 0, (qList w).count 1, (qList w).count 2,
   (qList w).count 3, (qList w).count 4, (qList w).count 5]

theorem qAllListed : ∀ σ : Equiv.Perm (Fin 6),
    qListed [(qList σ).count 0, (qList σ).count 1, (qList σ).count 2]
      [(qList σ).count 3, (qList σ).count 4, (qList σ).count 5] := by
  decide +kernel

def qPerm3 : List ℕ → List (List ℕ)
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | l => [l]

theorem qPerm3_mem : ∀ p ∈ qProfiles, ∀ x y z : Fin 7,
    (List.Perm [x.val, y.val, z.val] p.1 → [x.val, y.val, z.val] ∈ qPerm3 p.1) ∧
    (List.Perm [x.val, y.val, z.val] p.2 → [x.val, y.val, z.val] ∈ qPerm3 p.2) := by
  decide +kernel

def qKey : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 7 * qKey l

def qWitTable : List (ℕ × (Fin 6 → Fin 6)) :=
  [
   (6, ![0, 1, 2, 3, 4, 5]),
   (24, ![0, 1, 2, 5, 3, 4]),
   (42, ![2, 0, 1, 5, 3, 4]),
   (60, ![0, 1, 2, 3, 5, 4]),
   (78, ![0, 2, 1, 5, 3, 4]),
   (114, ![0, 2, 1, 3, 5, 4]),
   (150, ![0, 1, 2, 4, 5, 3]),
   (168, ![1, 2, 0, 5, 3, 4]),
   (204, ![0, 2, 1, 4, 5, 3]),
   (294, ![1, 2, 0, 4, 5, 3]),
   (690, ![0, 1, 4, 3, 2, 5]),
   (702, ![0, 5, 1, 3, 2, 4]),
   (714, ![2, 0, 4, 5, 3, 1]),
   (744, ![0, 1, 4, 5, 2, 3]),
   (750, ![0, 2, 4, 5, 3, 1]),
   (786, ![0, 2, 4, 3, 5, 1]),
   (792, ![0, 5, 1, 4, 2, 3]),
   (798, ![1, 0, 4, 5, 2, 3]),
   (882, ![1, 2, 4, 0, 5, 3]),
   (1374, ![0, 5, 4, 3, 2, 1]),
   (1386, ![2, 5, 4, 0, 3, 1]),
   (1470, ![1, 5, 4, 0, 2, 3]),
   (2058, ![3, 5, 4, 0, 2, 1]),
   (2754, ![0, 1, 5, 3, 2, 4]),
   (2760, ![0, 1, 4, 5, 3, 2]),
   (2766, ![0, 3, 1, 5, 2, 4]),
   (2796, ![0, 1, 4, 3, 5, 2]),
   (2802, ![0, 2, 4, 1, 3, 5]),
   (2808, ![0, 5, 1, 4, 3, 2]),
   (2814, ![1, 0, 4, 5, 3, 2]),
   (2844, ![0, 1, 5, 4, 2, 3]),
   (2850, ![0, 2, 5, 4, 3, 1]),
   (2856, ![1, 2, 5, 0, 3, 4]),
   (2892, ![0, 2, 4, 1, 5, 3]),
   (2898, ![1, 0, 5, 4, 2, 3]),
   (3438, ![0, 3, 4, 5, 2, 1]),
   (3480, ![0, 5, 4, 1, 2, 3]),
   (3486, ![1, 5, 4, 0, 3, 2]),
   (4806, ![0, 1, 5, 3, 4, 2]),
   (4818, ![0, 3, 1, 5, 4, 2]),
   (4830, ![2, 0, 5, 1, 3, 4]),
   (4860, ![0, 1, 5, 4, 3, 2]),
   (4866, ![0, 2, 5, 1, 3, 4]),
   (4902, ![0, 2, 5, 1, 4, 3]),
   (4908, ![0, 3, 1, 4, 5, 2]),
   (4914, ![1, 0, 5, 4, 3, 2]),
   (4998, ![1, 2, 5, 4, 0, 3]),
   (5490, ![0, 3, 4, 1, 2, 5]),
   (5496, ![0, 5, 4, 1, 3, 2]),
   (5502, ![2, 3, 4, 5, 0, 1]),
   (5538, ![0, 3, 5, 4, 2, 1]),
   (5544, ![1, 3, 5, 0, 2, 4]),
   (5586, ![1, 3, 4, 0, 5, 2]),
   (7554, ![0, 3, 5, 1, 2, 4]),
   (7596, ![0, 3, 4, 1, 5, 2]),
   (7602, ![1, 3, 4, 5, 0, 2]),
   (8232, ![3, 5, 4, 1, 0, 2]),
   (9606, ![0, 3, 5, 1, 4, 2]),
   (9618, ![2, 3, 5, 1, 0, 4]),
   (9702, ![1, 3, 5, 4, 0, 2]),
   (14406, ![4, 3, 5, 1, 0, 2]),
   (17160, ![0, 1, 4, 2, 3, 5]),
   (17166, ![0, 1, 3, 5, 2, 4]),
   (17172, ![0, 5, 1, 2, 3, 4]),
   (17202, ![0, 1, 3, 4, 2, 5]),
   (17208, ![0, 2, 3, 5, 4, 1]),
   (17214, ![0, 4, 1, 5, 2, 3]),
   (17220, ![1, 0, 3, 5, 2, 4]),
   (17250, ![0, 1, 4, 2, 5, 3]),
   (17256, ![0, 2, 4, 5, 1, 3]),
   (17262, ![1, 2, 4, 5, 3, 0]),
   (17298, ![0, 2, 3, 4, 5, 1]),
   (17304, ![1, 0, 4, 2, 5, 3]),
   (17844, ![0, 5, 4, 2, 3, 1]),
   (17886, ![0, 5, 3, 4, 2, 1]),
   (17892, ![1, 5, 3, 0, 2, 4]),
   (19218, ![0, 1, 3, 5, 4, 2]),
   (19224, ![0, 1, 5, 2, 3, 4]),
   (19230, ![0, 4, 1, 5, 3, 2]),
   (19260, ![0, 1, 5, 2, 4, 3]),
   (19266, ![0, 2, 5, 3, 1, 4]),
   (19272, ![0, 3, 1, 2, 5, 4]),
   (19278, ![1, 0, 5, 2, 3, 4]),
   (19308, ![0, 1, 3, 4, 5, 2]),
   (19314, ![0, 2, 3, 1, 5, 4]),
   (19320, ![1, 2, 3, 5, 0, 4]),
   (19356, ![0, 2, 5, 4, 1, 3]),
   (19362, ![1, 0, 3, 4, 5, 2]),
   (19896, ![0, 4, 5, 3, 2, 1]),
   (19902, ![0, 5, 3, 1, 2, 4]),
   (19908, ![2, 4, 5, 0, 3, 1]),
   (19944, ![0, 3, 4, 2, 5, 1]),
   (19950, ![1, 3, 4, 5, 2, 0]),
   (19992, ![1, 4, 5, 0, 2, 3]),
   (20580, ![3, 4, 5, 0, 2, 1]),
   (21954, ![0, 3, 5, 2, 4, 1]),
   (21960, ![0, 3, 4, 5, 1, 2]),
   (21966, ![2, 3, 5, 0, 1, 4]),
   (22002, ![0, 4, 5, 1, 2, 3]),
   (22008, ![1, 4, 5, 0, 3, 2]),
   (22050, ![1, 3, 5, 4, 2, 0]),
   (24018, ![0, 4, 5, 1, 3, 2]),
   (24060, ![0, 3, 5, 4, 1, 2]),
   (24066, ![1, 3, 5, 2, 0, 4]),
   (26754, ![3, 4, 5, 1, 0, 2]),
   (33618, ![0, 1, 3, 2, 4, 5]),
   (33630, ![0, 4, 1, 2, 3, 5]),
   (33642, ![2, 0, 3, 5, 1, 4]),
   (33672, ![0, 1, 3, 2, 5, 4]),
   (33678, ![0, 2, 3, 5, 1, 4]),
   (33714, ![0, 2, 3, 4, 1, 5]),
   (33720, ![0, 4, 1, 2, 5, 3]),
   (33726, ![1, 0, 3, 2, 5, 4]),
   (33810, ![1, 2, 3, 4, 5, 0]),
   (34302, ![0, 5, 3, 2, 4, 1]),
   (34308, ![0, 4, 3, 5, 2, 1]),
   (34314, ![2, 5, 3, 0, 1, 4]),
   (34350, ![0, 5, 4, 2, 1, 3]),
   (34356, ![1, 5, 4, 2, 3, 0]),
   (34398, ![1, 5, 3, 4, 2, 0]),
   (36360, ![0, 3, 4, 2, 1, 5]),
   (36366, ![0, 4, 5, 2, 3, 1]),
   (36372, ![2, 3, 4, 5, 1, 0]),
   (36408, ![0, 5, 3, 4, 1, 2]),
   (36414, ![1, 5, 3, 2, 0, 4]),
   (36456, ![1, 3, 4, 2, 5, 0]),
   (38418, ![0, 4, 5, 3, 1, 2]),
   (38424, ![0, 3, 5, 2, 1, 4]),
   (38430, ![2, 4, 5, 1, 3, 0]),
   (38466, ![0, 4, 3, 1, 5, 2]),
   (38472, ![1, 4, 3, 5, 0, 2]),
   (38514, ![1, 4, 5, 2, 0, 3]),
   (39102, ![3, 4, 5, 0, 1, 2]),
   (50772, ![0, 5, 3, 2, 1, 4]),
   (50814, ![0, 4, 3, 2, 5, 1]),
   (50820, ![1, 4, 3, 5, 2, 0]),
   (51450, ![3, 5, 4, 2, 1, 0]),
   (52830, ![0, 4, 3, 5, 1, 2]),
   (52872, ![0, 4, 5, 2, 1, 3]),
   (52878, ![1, 4, 5, 2, 3, 0]),
   (57624, ![4, 3, 5, 2, 1, 0]),
   (67230, ![0, 4, 3, 2, 1, 5]),
   (67242, ![2, 4, 3, 5, 1, 0]),
   (67326, ![1, 4, 3, 2, 5, 0]),
   (69972, ![3, 4, 5, 2, 1, 0]),
   (100842, ![5, 4, 3, 2, 1, 0])
  ]

def qWit (v : List ℕ) : Fin 6 → Fin 6 := ((qWitTable.lookup (qKey v))).getD id

abbrev qGood (v : List ℕ) : Prop := Function.Injective (qWit v) ∧ qCnt (qWit v) = v

theorem qWitOk : ∀ p ∈ qProfiles,
    (∀ ev ∈ qPerm3 p.1, ∀ od ∈ qPerm3 p.2, qGood (ev ++ od)) ∧
    (∀ ev ∈ qPerm3 p.2, ∀ od ∈ qPerm3 p.1, qGood (ev ++ od)) := by
  decide +kernel

theorem qReindex {α : Type} (f : Fin 6 → α) (ψ : Fin 6 ≃ Fin 6) :
    Finset.univ.val.map f = Finset.univ.val.map (f ∘ ψ) := by
  have h := congrArg Finset.val (Finset.map_univ_equiv ψ)
  rw [Finset.map_val, Equiv.coe_toEmbedding] at h
  rw [← Multiset.map_map, h]

theorem qMap (w : Fin 6 → Fin 6) :
    Finset.univ.val.map (fun i => qe i * (qe (w i))⁻¹) = Multiset.map qe (qList w : Multiset (Fin 6)) := by
  have h : (fun i => qe i * (qe (w i))⁻¹) = fun i => qe (qMul i (qInv (w i))) := by
    funext i
    rw [qe_mul, qe_inv]
  rw [h]
  rfl

theorem qCount (w : Fin 6 → Fin 6) (k : Fin 6) :
    (Multiset.map qe (qList w : Multiset (Fin 6))).count (qe k) = (qList w).count k := by
  rw [Multiset.count_map_eq_count' qe _ qe_inj, Multiset.coe_count]

theorem qMain (A : Multiset (Equiv.Perm (Fin 3))) (hA : A.card = 6) :
    (∃ b c : Fin 6 → Equiv.Perm (Fin 3),
      Function.Bijective b ∧ Function.Bijective c ∧
        A = Finset.univ.val.map (fun i => b i * (c i)⁻¹)) ↔
      qListed [A.count (qe 0), A.count (qe 1), A.count (qe 2)]
        [A.count (qe 3), A.count (qe 4), A.count (qe 5)] := by
  have qe_bij : Function.Bijective qe := ⟨qe_inj, qe_surj⟩
  constructor
  · rintro ⟨b, c, hb, hc, rfl⟩
    let eq := Equiv.ofBijective qe qe_bij
    let bq := Equiv.ofBijective b hb
    let cq := Equiv.ofBijective c hc
    let ψ : Fin 6 ≃ Fin 6 := eq.trans bq.symm
    let σ : Equiv.Perm (Fin 6) := ψ.trans (cq.trans eq.symm)
    have hbψ : ∀ i, b (ψ i) = qe i := fun i => bq.apply_symm_apply (qe i)
    have hcψ : ∀ i, c (ψ i) = qe (σ i) := fun i => (eq.apply_symm_apply (c (ψ i))).symm
    have hA' : Finset.univ.val.map (fun i => b i * (c i)⁻¹) =
        Multiset.map qe (qList σ : Multiset (Fin 6)) := by
      rw [qReindex _ ψ, ← qMap σ]
      congr 1
      funext i
      simp only [Function.comp_apply, hbψ, hcψ]
    rw [hA', qCount, qCount, qCount, qCount, qCount, qCount]
    exact qAllListed σ
  · rintro ⟨p, hp, hcase⟩
    have hle : ∀ x, A.count x < 7 := fun x => by
      have := Multiset.count_le_card x A
      omega
    have hmem := qPerm3_mem p hp ⟨A.count (qe 0), hle _⟩ ⟨A.count (qe 1), hle _⟩
      ⟨A.count (qe 2), hle _⟩
    have hmem' := qPerm3_mem p hp ⟨A.count (qe 3), hle _⟩ ⟨A.count (qe 4), hle _⟩
      ⟨A.count (qe 5), hle _⟩
    have hgood : qGood [A.count (qe 0), A.count (qe 1), A.count (qe 2),
        A.count (qe 3), A.count (qe 4), A.count (qe 5)] := by
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (qWitOk p hp).1 _ (hmem.1 h1) _ (hmem'.2 h2)
      · exact (qWitOk p hp).2 _ (hmem.2 h1) _ (hmem'.1 h2)
    obtain ⟨hinj, hcnt⟩ := hgood
    set w := qWit [A.count (qe 0), A.count (qe 1), A.count (qe 2),
        A.count (qe 3), A.count (qe 4), A.count (qe 5)] with hw
    refine ⟨qe, qe ∘ w, qe_bij, qe_bij.comp hinj.bijective_of_finite, ?_⟩
    rw [show (fun i => qe i * ((qe ∘ w) i)⁻¹) = fun i => qe i * (qe (w i))⁻¹ from rfl, qMap w]
    ext x
    obtain ⟨k, rfl⟩ := qe_surj x
    rw [qCount]
    simp only [qCnt, List.cons.injEq] at hcnt
    obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hcnt
    fin_cases k
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
    · exact h4.symm
    · exact h5.symm

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro A hA
  exact qMain A hA
