import Mathlib

open SimpleGraph

/-- Graph isomorphism on graphs with no induced four-vertex path. -/
def CographCospectrality.isoSetoid (n : ℕ) :
    Setoid {G : SimpleGraph (Fin n) // ¬ (pathGraph 4).IsIndContained G} where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev CographCospectrality.Class (n : ℕ) := Quotient (CographCospectrality.isoSetoid n)

def CographCospectrality.connected {n : ℕ} :
    CographCospectrality.Class n → Prop :=
  Quotient.lift (fun G => G.val.Connected) (fun _ _ ⟨e⟩ => propext e.connected_iff)

open Classical in
/-- The characteristic polynomial of the ordinary Laplacian, using a representative. -/
noncomputable def CographCospectrality.lapPoly {n : ℕ}
    (c : CographCospectrality.Class n) : Polynomial ℤ :=
  (c.out.val.lapMatrix ℤ).charpoly

/-- The characteristic polynomial of the distance Laplacian for a connected class. -/
noncomputable def CographCospectrality.distanceLapPoly {n : ℕ}
    (c : CographCospectrality.Class n) : Polynomial ℤ :=
  let d : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => c.out.val.dist i j
  (Matrix.diagonal (fun i => ∑ j, d i j) - d).charpoly

/-- Classes whose spectrum determines them within the indicated population. -/
abbrev CographCospectrality.Singleton {n : ℕ} (population : CographCospectrality.Class n → Prop)
    (spectrum : CographCospectrality.Class n → Polynomial ℤ) :=
  {c // population c ∧ ∀ d, population d → spectrum d = spectrum c → d = c}

def wishpool_target_prop : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
    (Nat.card (CographCospectrality.Singleton (n := n) (fun _ => True)
        CographCospectrality.lapPoly) : ℝ) <
      ε * Nat.card (CographCospectrality.Class n) ∧
    (Nat.card (CographCospectrality.Singleton (n := n) CographCospectrality.connected
        CographCospectrality.lapPoly) : ℝ) <
      ε * Nat.card {c : CographCospectrality.Class n // CographCospectrality.connected c} ∧
    (Nat.card (CographCospectrality.Singleton (n := n) CographCospectrality.connected
        CographCospectrality.distanceLapPoly) : ℝ) <
      ε * Nat.card {c : CographCospectrality.Class n // CographCospectrality.connected c}
