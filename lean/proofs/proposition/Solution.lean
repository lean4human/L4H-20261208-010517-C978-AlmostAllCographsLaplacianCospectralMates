-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraLaplacianCospectrality

open D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree

private def classEquiv (n : ℕ) : CographCospectrality.Class n ≃ CographClass n :=
  Quotient.congr
    (Equiv.subtypeEquivRight fun _ => SimpleGraph.isP4Free_iff_not_pathGraph_four_isIndContained.symm)
    (fun _ _ => Iff.rfl)

private theorem connected_iff {n : ℕ} (c : CographCospectrality.Class n) :
    CographCospectrality.connected c ↔ classConnected (classEquiv n c) := by
  induction c using Quotient.inductionOn with
  | h G => rfl

open Classical in
private theorem lapPoly_eq {n : ℕ} (c : CographCospectrality.Class n) :
    CographCospectrality.lapPoly c = classLapCharpoly (classEquiv n c) := by
  rw [CographCospectrality.lapPoly, ← lapCharpoly_eq]
  have h : classLapCharpoly (classEquiv n (Quotient.mk _ c.out)) = lapCharpoly c.out.val :=
    rfl
  simpa only [Quotient.out_eq] using h.symm

open Classical in
private theorem distanceLapPoly_eq {n : ℕ} (c : CographCospectrality.Class n)
    (hc : CographCospectrality.connected c) :
    CographCospectrality.distanceLapPoly c = classDistanceLaplacianCharpoly (classEquiv n c) := by
  have hconn : c.out.val.Connected := by
    change CographCospectrality.connected (Quotient.mk _ c.out)
    rwa [Quotient.out_eq]
  have h : classDistanceLaplacianCharpoly (classEquiv n (Quotient.mk _ c.out)) =
      if c.out.val.Connected then (distanceLaplacian c.out.val).charpoly else 0 :=
    rfl
  rw [Quotient.out_eq, ite_eq_left hconn] at h
  exact h.symm

private theorem singleton_iff {α β γ : Type} (e : α ≃ β)
    {P : α → Prop} {Q : β → Prop} {f : α → γ} {g : β → γ}
    (hP : ∀ c, P c ↔ Q (e c)) (hpoly : ∀ c, P c → f c = g (e c)) (c : α) :
    (P c ∧ ∀ d, P d → f d = f c → d = c) ↔
      (Q (e c) ∧ ∀ d, Q d → g d = g (e c) → d = e c) := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨(hP c).mp hc, fun d hd hdc => ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective d
    have ha := (hP a).mpr hd
    exact congrArg e (h a ha (by rwa [hpoly a ha, hpoly c hc]))
  · rintro ⟨hc, h⟩
    have hp := (hP c).mpr hc
    exact ⟨hp, fun d hd hdc => e.injective
      (h (e d) ((hP d).mp hd) (by rwa [hpoly d hd, hpoly c hp] at hdc))⟩

private theorem allSingleton_card (n : ℕ) :
    Nat.card (CographCospectrality.Singleton (n := n) (fun _ => True)
        CographCospectrality.lapPoly) =
      Nat.card (SingletonLapFiber (n := n) (fun _ => True)) :=
  Nat.card_congr ((classEquiv n).subtypeEquiv
    (singleton_iff (classEquiv n) (P := fun _ => True) (Q := fun _ => True)
      (fun _ => Iff.rfl) (fun c _ => lapPoly_eq c)))

private theorem connectedClass_card (n : ℕ) :
    Nat.card {c : CographCospectrality.Class n // CographCospectrality.connected c} =
      Nat.card (ConnectedCographClass n) :=
  Nat.card_congr ((classEquiv n).subtypeEquiv (fun c => connected_iff c))

private theorem connectedLapSingleton_card (n : ℕ) :
    Nat.card (CographCospectrality.Singleton (n := n) CographCospectrality.connected
        CographCospectrality.lapPoly) =
      Nat.card (SingletonLapFiber (@classConnected n)) :=
  Nat.card_congr ((classEquiv n).subtypeEquiv
    (singleton_iff (classEquiv n) (fun c => connected_iff c) (fun c _ => lapPoly_eq c)))

private theorem connectedDistanceSingleton_card (n : ℕ) :
    Nat.card (CographCospectrality.Singleton (n := n) CographCospectrality.connected
        CographCospectrality.distanceLapPoly) =
      Nat.card (SingletonDistanceLaplacianFiber n) :=
  Nat.card_congr ((classEquiv n).subtypeEquiv
    (singleton_iff (classEquiv n) (fun c => connected_iff c) distanceLapPoly_eq))

theorem wishpool_solution : wishpool_target_prop := by
  intro ε hε
  obtain ⟨N, hN, hbound⟩ := D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree.result ε hε
  refine ⟨N, hN, fun n hn => ?_⟩
  simpa only [allSingleton_card, Nat.card_congr (classEquiv n), connectedClass_card,
    connectedLapSingleton_card, connectedDistanceSingleton_card] using hbound n hn
