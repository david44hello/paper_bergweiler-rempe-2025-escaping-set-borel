/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Scheme
public import Escaping.Dynamics.Readout
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecificLimits.Basic

/-! # From arbitrarily close landings to a simultaneous Wadge embedding -/

@[expose] public section
noncomputable section
namespace Escaping.Itinerary
open Set Metric PiNat Filter Topology

variable {X : Type*} [MetricSpace X]

/-- A state records the center, its latest landing time and the preceding digit.
The label of the root is immaterial for the limiting orbit. -/
structure State (X : Type*) where
  center : X
  time : ℕ
  label : ℕ

/-- Open conditions imposed between two successive landing times. -/
def window (u : ℕ → X → ℝ) (r : ℕ → ℝ) (m a : ℕ) (p q : State X) (s : ℕ) : Set X :=
  {z | r m < u s z ∧ u q.time z < r (a+1) ∧
    ∀ j ∈ Icc p.time q.time, r (min p.label a) < u j z}

theorem window_open {u : ℕ → X → ℝ} (hu : ∀ n, Continuous (u n)) (r : ℕ → ℝ)
    (m a : ℕ) (p q : State X) (s : ℕ) : IsOpen (window u r m a p q s) := by
  have e : window u r m a p q s =
      {z | r m < u s z} ∩ ({z | u q.time z < r (a+1)} ∩
        ⋂ j ∈ Icc p.time q.time, {z | r (min p.label a) < u j z}) := by
    ext z; simp [window]
  rw [e]
  exact (isOpen_lt continuous_const (hu s)).inter ((isOpen_lt (hu q.time) continuous_const).inter
    ((finite_Icc ..).isOpen_biInter (fun j _ => isOpen_lt continuous_const (hu j))))

/-- The analytic landing task asks only for one new center inside an arbitrary
open neighborhood. Disjoint branch neighborhoods are constructed below. -/
def CanLand (u : ℕ → X → ℝ) (r rate : ℕ → ℝ) (valid : ℕ → State X → Prop) : Prop :=
  ∀ m p, valid m p → ∀ a (W : Set X), IsOpen W → p.center ∈ W →
    ∃ q s, valid (m+1) q ∧ q.label = a ∧ q.center ∈ W ∧ q.center ≠ p.center ∧
      p.time < s ∧ s ≤ q.time ∧ m ≤ q.time ∧ r (a+1) < rate (q.time-m) ∧
      q.center ∈ window u r m a p q s

structure Node (X : Type*) where
  st : State X
  spike : ℕ
  rad : ℝ
  pos : 0 < rad

private theorem split {p : X} {V : Set X} (hV : V ∈ 𝓝 p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ closedBall p ε ⊆ V := by
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨min (ε/2) δ, lt_min (by linarith) hδ,min_le_right ..,?_⟩
  exact (closedBall_subset_ball (lt_of_le_of_lt (min_le_left ..) (by linarith))).trans hsub

theorem choose_family {u : ℕ → X → ℝ} {valid : ℕ → State X → Prop}
    (hu : ∀ m p, valid m p → ∀ n, ContinuousAt (u n) p.center) {r rate : ℕ → ℝ} (land : CanLand u r rate valid) (m : ℕ)
    (p : Node X) (hp : valid m p.st) :
    ∃ c : ℕ → Node X, (∀ a, valid (m+1) (c a).st ∧ (c a).st.label = a ∧ p.st.time < (c a).spike ∧
      (c a).spike ≤ (c a).st.time ∧ m ≤ (c a).st.time ∧ r (a+1) < rate ((c a).st.time-m) ∧
      (c a).rad ≤ (1/2:ℝ)^(m+1) ∧ closedBall (c a).st.center (c a).rad ⊆
        ball p.st.center p.rad ∩ window u r m a p.st (c a).st (c a).spike) ∧
      Pairwise (fun a b => Disjoint (closedBall (c a).st.center (c a).rad) (closedBall (c b).st.center (c b).rad)) := by
  classical
  let Good (a : ℕ) (q : Node X) := valid (m+1) q.st ∧ q.st.label=a ∧ p.st.time<q.spike ∧
    q.spike≤q.st.time ∧ m≤q.st.time ∧ r (a+1)<rate (q.st.time-m) ∧
    q.rad ≤ (1/2:ℝ)^(m+1) ∧ closedBall q.st.center q.rad ⊆
      ball p.st.center p.rad ∩ window u r m a p.st q.st q.spike
  have pick (a : ℕ) (ρ : ℝ) (hρ : 0 < ρ) : ∃ q : Node X, Good a q ∧
      0 < dist p.st.center q.st.center-q.rad ∧ dist p.st.center q.st.center+q.rad < ρ := by
    let W := ball p.st.center (min p.rad ρ)
    obtain ⟨t,s,hv,hl,ht,hn,hs,hst,hm,hfast,hw⟩ := land m p.st hp a W isOpen_ball
      (mem_ball_self (lt_min p.pos hρ))
    have dpos : 0 < dist p.st.center t.center := dist_pos.mpr hn.symm
    have dlt : dist p.st.center t.center < min p.rad ρ := by simpa [W,dist_comm] using ht
    let V := ball p.st.center p.rad ∩ window u r m a p.st t s
    have wh : window u r m a p.st t s ∈ 𝓝 t.center := by
      have H : (⋂ j ∈ Icc p.st.time t.time, {z | r (min p.st.label a) < u j z}) ∈ 𝓝 t.center :=
        (Filter.biInter_mem (finite_Icc ..)).mpr (fun j hj =>
          (hu _ _ hv j).tendsto (Ioi_mem_nhds (hw.2.2 j hj)))
      have A : {x | r m < u s x} ∈ 𝓝 t.center := (hu _ _ hv s).tendsto (Ioi_mem_nhds hw.1)
      have B : {x | u t.time x < r (a+1)} ∈ 𝓝 t.center := (hu _ _ hv t.time).tendsto (Iio_mem_nhds hw.2.1)
      apply Filter.mem_of_superset (Filter.inter_mem A (Filter.inter_mem B H))
      exact fun z h => ⟨h.1,h.2.1,fun j hj => mem_iInter.mp (mem_iInter.mp h.2.2 j) hj⟩
    have intV : t.center ∈ V := ⟨by rw [mem_ball,dist_comm]; exact lt_of_lt_of_le dlt (min_le_left ..),hw⟩
    let lim := min ((1/2:ℝ)^(m+1)) (min (dist p.st.center t.center/2) ((ρ-dist p.st.center t.center)/2))
    have dρ := dlt.trans_le (min_le_right ..)
    obtain ⟨ε,hε,hle,hsub⟩ := split (Filter.inter_mem (isOpen_ball.mem_nhds intV.1) wh) lim (lt_min (by positivity) (lt_min (by linarith) (by linarith)))
    have hb := (le_min_iff.mp (show ε ≤ lim from hle)).2
    exact ⟨⟨t,s,ε,hε⟩,⟨hv,hl,hs,hst,hm,hfast,hle.trans (min_le_left ..),hsub⟩,
      by change 0 < _-ε; linarith [(le_min_iff.mp hb).1],
      by change _+ε < ρ; linarith [(le_min_iff.mp hb).2]⟩
  let c' : (a : ℕ) → {q : Node X // Good a q ∧ 0 < dist p.st.center q.st.center-q.rad} :=
    Nat.rec (let h := pick 0 p.rad p.pos; ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1⟩)
      (fun a last => let h := pick (a+1) _ last.property.2
                     ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1⟩)
  let c (a : ℕ) := (c' a).val
  have next (a : ℕ) : dist p.st.center (c (a+1)).st.center + (c (a+1)).rad <
      dist p.st.center (c a).st.center - (c a).rad := (pick (a+1) _ (c' a).property.2).choose_spec.2.2
  let hi (a : ℕ) := dist p.st.center (c a).st.center + (c a).rad
  have dec : Antitone hi := antitone_nat_of_succ_le (fun a => by
    dsimp [hi]; linarith [next a,(c a).pos])
  have apart {a b : ℕ} (ab : a<b) : Disjoint (closedBall (c a).st.center (c a).rad)
      (closedBall (c b).st.center (c b).rad) := by
    apply disjoint_left.mpr
    intro x hx hy
    have bound := (dec (show a+1 ≤ b from ab)).trans_lt (next a)
    change dist p.st.center (c b).st.center + _ < _ at bound
    change dist x _ ≤ _ at hx hy
    linarith only [bound,hx,hy,dist_triangle p.st.center x (c a).st.center,
      dist_triangle_right p.st.center x (c b).st.center]
  exact ⟨c,fun a => (c' a).property.1, fun a b h => (lt_or_gt_of_ne h).elim apart (fun h => (apart h).symm)⟩

end Escaping.Itinerary
