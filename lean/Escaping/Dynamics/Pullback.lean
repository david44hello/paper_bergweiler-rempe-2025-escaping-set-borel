/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Branch
public import Mathlib.Analysis.Complex.OpenMapping

/-! # Pulling back a dip through the earlier finite orbit -/

@[expose] public section
noncomputable section
namespace Escaping.Itinerary
open Set Filter Topology

/-- A target point has a shifted orbit dominating the common growth scale. -/
def dominates (f : ℂ → ℂ) (growth : ℕ → ℝ) (p : ℂ) : Prop :=
  ∃ L : ℕ, ∀ n, growth n ≤ ‖f^[L+n] p‖

/-- Local analytic input: a sufficiently high orbit can be perturbed to
land on the target level, while the intervening finite orbit stays above
the lower cutoff. The landing has arbitrarily long high continuation. -/
def dips (f : ℂ → ℂ) (E : Set ℂ) (growth r : ℕ → ℝ) : Prop :=
  ∀ a (q : ℂ), q ∈ E → (∀ n, max (2*r (a+1)) (growth n) ≤ ‖f^[n] q‖) →
    ∀ W : Set ℂ, IsOpen W → q ∈ W → ∃ w ∈ W, ∃ t : ℕ,
      f^[t] w ∈ E ∧ ‖f^[t] w‖ < r (a+1) ∧
      (∀ j ≤ t, r a < ‖f^[j] w‖) ∧ ∀ j, r a < ‖f^[j] (f^[t] w)‖

def landingState (f : ℂ → ℂ) (E J : Set ℂ) (r : ℕ → ℝ) (p : State J) :=
  p.center.val ∈ E ∧ ∀ n ≥ p.time, r p.label < ‖f^[n] p.center.val‖

private theorem iterate_open (f : ℂ → ℂ) (hf : IsOpenMap f) (s : ℕ) : IsOpenMap (f^[s]) := by
  induction s with
  | zero => intro U hU; simpa using hU
  | succ s ih => exact ih.comp hf

/-- The finite-orbit inequalities needed by the tree follow by pulling the
dip neighborhood back through an open iterate. The target and Julia-set
requirements appear explicitly as hypotheses. -/
theorem land_of_dips (f : ℂ → ℂ) (hf : Continuous f) (ho : IsOpenMap f)
    (J E : Set ℂ) (sub : E ⊆ J) (inv : ∀ z, f z ∈ E ↔ z ∈ E)
    (growth r rate : ℕ → ℝ) (gmono : Monotone growth) (gg : Tendsto growth atTop atTop)
    (rm : Monotone r) (rg : Tendsto rate atTop atTop)
    (fast : ∀ z ∈ E, dominates f growth z) (dip : dips f E growth r) :
    CanLand (fun n (z : J) => ‖f^[n] z.val‖) r rate (fun _ => landingState f E J r) := by
  have itInv (n : ℕ) (z : ℂ) : f^[n] z ∈ E ↔ z ∈ E := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',inv,ih]
  intro m p hp a W hW hpW
  obtain ⟨O,hO,hWO⟩ := isOpen_induced_iff.mp hW
  have hpO : p.center.val ∈ O := by change p.center ∈ Subtype.val ⁻¹' O; rwa [hWO]
  obtain ⟨L,hL⟩ := fast _ hp.1
  obtain ⟨K,hK⟩ := eventually_atTop.mp (gg.eventually (eventually_gt_atTop (max (2*r (a+1)) (max (r (a+1)) (r m)))))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rg.eventually (eventually_gt_atTop (r (a+1))))
  let s := L+K+p.time+m+N+1
  have sm : m ≤ s := by dsimp [s]; omega
  have st : p.time < s := by dsimp [s]; omega
  have large (j) : max (2*r (a+1)) (max (r (a+1)) (r m)) < ‖f^[s+j] p.center.val‖ := by
    have eq : L+(s+j-L)=s+j := by dsimp [s]; omega
    have bound := hL (s+j-L)
    rw [eq] at bound
    exact (hK (s+j-L) (by dsimp [s]; omega)).trans_le bound
  have fast' (j) : growth j ≤ ‖f^[s+j] p.center.val‖ := by
    have eq : L+(s+j-L)=s+j := by dsimp [s]; omega
    have bound := hL (s+j-L)
    rw [eq] at bound
    exact (gmono (by dsimp [s]; omega : j ≤ s+j-L)).trans bound
  let q := f^[s] p.center.val
  have qE : q ∈ E := (itInv _ _).mpr hp.1
  let V := O ∩ ({z | r m < ‖f^[s] z‖} ∩
    ⋂ j ∈ Icc p.time s, {z | r p.label < ‖f^[j] z‖})
  have openV : IsOpen V := hO.inter ((isOpen_lt continuous_const (hf.iterate _).norm).inter
    ((finite_Icc ..).isOpen_biInter (fun j _ => isOpen_lt continuous_const (hf.iterate j).norm)))
  have inV : p.center.val ∈ V := by
    refine ⟨hpO,?_,mem_iInter.mpr fun j => mem_iInter.mpr fun hj => hp.2 j hj.1⟩
    simpa using ((le_max_right (r (a+1)) (r m)).trans (le_max_right ..)).trans_lt (large 0)
  have shift (j : ℕ) : f^[j] q = f^[s+j] p.center.val := by
    rw [Nat.add_comm s,Function.iterate_add_apply]
  obtain ⟨w,⟨z,hz,he⟩,t,landE,below,above,future⟩ := dip a q qE
    (fun j => by rw [shift]; exact max_le ((le_max_left ..).trans (large j).le) (fast' j))
    (f^[s] '' V) (iterate_open f ho s V openV) (mem_image_of_mem _ inV)
  have eq (j : ℕ) : f^[s+j] z = f^[j] w := by rw [Nat.add_comm s,Function.iterate_add_apply,he]
  have zE : z ∈ E := (itInv (s+t) z).mp (by rwa [eq])
  let z' : J := ⟨z,sub zE⟩
  let q' : State J := ⟨z',s+t,a⟩
  have ne : z ≠ p.center.val := by
    intro h
    have bound := ((le_max_left (r (a+1)) (r m)).trans (le_max_right ..)).trans_lt (large t)
    rw [← h,eq] at bound
    exact below.not_ge bound.le
  refine ⟨q',s,⟨zE,?_⟩,rfl,?_,fun e => ne (congrArg Subtype.val e),st,Nat.le_add_right ..,?_,?_,?_⟩
  · intro n hn
    change s+t ≤ n at hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    change r a < ‖f^[s+t+j] z‖
    rw [Nat.add_comm (s+t),Function.iterate_add_apply,eq]
    exact future j
  · change z' ∈ W
    rw [← hWO]
    exact hz.1
  · change m ≤ s+t; omega
  · change r (a+1) < rate (s+t-m)
    apply hN
    dsimp [s]; omega
  · refine ⟨hz.2.1,?_,?_⟩
    · change ‖f^[s+t] z‖ < r (a+1)
      rwa [eq]
    · intro j hj
      rcases le_total j s with l|l
      · exact (rm (min_le_left ..)).trans_lt ((mem_iInter.mp (mem_iInter.mp hz.2.2 j) ⟨hj.1,l⟩))
      · have hjs : j-s ≤ t := by have h := hj.2; change j ≤ s+t at h; omega
        have ee : s+(j-s)=j := by omega
        change r (min p.label a) < ‖f^[j] z‖
        rw [← ee,eq]
        exact (rm (min_le_right ..)).trans_lt (above _ hjs)

end Escaping.Itinerary
