module

public import Upper.Split
public import Upper.Count

@[expose] public section

open Finset SimpleGraph

namespace Erdos934.Upper

/-- The search for `mode` is complete: the top of the tree is refuted down to the paths in `Lp`,
and each subtree at a path in `Lp` is refuted. -/
def ModeDone (mode : ℕ) : Prop :=
  ∃ Lp : List (List ℕ), refuteP mode Lp 40 [] = true ∧ ∀ p ∈ Lp, refute mode 40 (nodeAt p) = true

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem false_of_modeDone [DecidableRel G.Adj] {u v : Fin n} {mode : ℕ} (hD : ModeDone mode)
    (hH : Hyp G u v mode)
    (huv : G.Adj u v) (hdeg : ∀ w, (univ.filter (G.Adj w)).card ≤ 3)
    (hreg : ∀ w y, G.Adj w y → (univ.filter (G.Adj w)).card = 3)
    (hnf : ¬ Erdos934.HasFarEdges G 3) (hm : 23 ≤ G.edgeSet.ncard) : False := by
  obtain ⟨Lp, htop, hleaves⟩ := hD
  exact refuteP_sound hH huv hdeg hreg hnf hm
    (fun p hp φ hM => refute_sound hH huv hdeg hreg hnf hm 40 _ φ hM (hleaves p hp))
    40 [] _ (match_root huv) htop

theorem far_of_modes (h2 : ModeDone 2) (h3 : ModeDone 3) (h4 : ModeDone 4) (h5 : ModeDone 5)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hdeg0 : ∀ v, (G.neighborSet v).ncard ≤ 3)
    (hm : 23 ≤ G.edgeSet.ncard) : Erdos934.HasFarEdges G 3 := by
  classical
  by_contra hnf
  have hdeg : ∀ w, (univ.filter (G.Adj w)).card ≤ 3 := by
    intro w
    have := hdeg0 w
    have e : G.neighborSet w = ↑(univ.filter (G.Adj w)) := by ext; simp
    rwa [e, Set.ncard_coe_finset] at this
  have hreg : ∀ w y, G.Adj w y → (univ.filter (G.Adj w)).card = 3 := by
    intro w y hwy
    by_contra hne
    have := card_le_22 hdeg hnf hwy (by have := hdeg w; omega)
    omega
  have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u₀ v₀ =>
  have huv₀ : G.Adj u₀ v₀ := he
  have F := fun {u v : Fin n} {mode : ℕ} (hD : ModeDone mode) (hH : Hyp G u v mode)
    (huv : G.Adj u v) => false_of_modeDone hD hH huv hdeg hreg hnf hm
  by_cases c2 : ∃ u v, G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v
  · obtain ⟨u, v, huv, hr⟩ := c2
    exact F h2 ⟨fun _ => hr, by omega, by omega, by omega, by omega, by omega⟩ huv
  have t3 : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False :=
    fun a b c hab hbc hca => c2 ⟨a, c, hca.symm, b, hab, hbc⟩
  by_cases c3 : ∃ u v, G.Adj u v ∧ ∃ w z, G.Adj u w ∧ G.Adj w z ∧ G.Adj z v ∧ w ≠ v ∧ z ≠ u
  · obtain ⟨u, v, huv, hr⟩ := c3
    exact F h3 ⟨by omega, fun _ => hr, by omega, fun _ => t3, by omega, by omega⟩ huv
  have t4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun a b c d hab hbc hcd hda hac hbd =>
      c3 ⟨a, d, hda.symm, b, c, hab, hbc, hcd, hbd, fun h => hac h.symm⟩
  by_cases c4 : ∃ u v, G.Adj u v ∧ ∃ w c z, G.Adj u w ∧ G.Adj w c ∧ G.Adj c z ∧ G.Adj z v ∧
      u ≠ c ∧ u ≠ z ∧ w ≠ z ∧ w ≠ v ∧ c ≠ v
  · obtain ⟨u, v, huv, hr⟩ := c4
    exact F h4 ⟨by omega, by omega, fun _ => hr, fun _ => t3, fun _ => t4, by omega⟩ huv
  have t5 : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
      a ≠ c → a ≠ d → b ≠ d → b ≠ e → c ≠ e → False :=
    fun a b c d e hab hbc hcd hde hea hac had hbd hbe hce =>
      c4 ⟨a, e, hea.symm, b, c, d, hab, hbc, hcd, hde, hac, had, hbd, hbe, hce⟩
  exact F h5 ⟨by omega, by omega, by omega, fun _ => t3, fun _ => t4, fun _ => t5⟩ huv₀

theorem h_three_three_le_of_modes (h2 : ModeDone 2) (h3 : ModeDone 3) (h4 : ModeDone 4)
    (h5 : ModeDone 5) : Erdos934.h 3 3 ≤ 23 := by
  unfold Erdos934.h
  exact Nat.sInf_le (fun n G hd hm => far_of_modes h2 h3 h4 h5 n G hd hm)

end Erdos934.Upper
