/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.MeroLadder
public import Escaping.Dynamics.Branch

/-! # Pullback of meromorphic landing times with finite-orbit guards -/

@[expose] public section
noncomputable section
namespace Escaping.Orbit
open Set Filter Metric Topology PoleChasing Dip Itinerary
open scoped OnePoint

variable {f : ℂ → Sphere}

def seedState (r : ℕ → ℝ) (p : State (PoleChasing.julia f)) :=
  p.center.val ∈ skeleton f ∧ ∀ n ≥ p.time, r p.label < ‖orbitValue f n p.center.val‖

theorem Ladder.canLand (T : Ladder f) (hf : SphericalMeromorphic f) (essential : EssentialAtInfinity f)
    (forward : ForwardSeeds f) (back : BackwardSeeds f) (rate : ℕ → ℝ) (grow : Tendsto rate atTop atTop) :
    CanLand (fun n (z : PoleChasing.julia f) => ‖orbitValue f n z.val‖) T.r rate
      (fun _ => seedState (f := f) T.r) := by
  intro m p hp a U hU hpU
  obtain ⟨O,hO,eO⟩ := isOpen_induced_iff.mp hU
  have hpO : p.center.val ∈ O := by change p.center ∈ Subtype.val ⁻¹' O; rwa [eO]
  obtain ⟨L,hL⟩ := skeleton_bound hp.1
  let b (n : ℕ) := Real.exp (2^(n+1) : ℝ)
  have bg : Tendsto b atTop atTop := Real.tendsto_exp_atTop.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp (tendsto_add_atTop_nat 1))
  have mono : Monotone b := fun _ _ h => Real.exp_le_exp.mpr (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ h))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (bg.eventually (eventually_gt_atTop (max (T.r (a+1)) (T.r m))))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (grow.eventually (eventually_gt_atTop (T.r (a+1))))
  let s := L+K+p.time+m+N+1
  have st : p.time < s := by dsimp [s]; omega
  let q := orbitValue f s p.center.val
  have livep := skeleton_live hp.1
  have eq0 := finite_orbitValue livep s
  have shift (j : ℕ) : orbitValue f (s+j) p.center.val = orbitValue f j q :=
    congrArg (fun v : Sphere => v.elim 0 id) (atTime_add_of_eq eq0 j)
  have large (j : ℕ) : max (T.r (a+1)) (T.r m) < ‖orbitValue f j q‖ ∧ b j ≤ ‖orbitValue f j q‖ := by
    rw [← shift]
    have h := hL (s+j-L)
    rw [show L+(s+j-L)=s+j by dsimp [s]; omega] at h
    exact ⟨(hK _ (by dsimp [s]; omega : K ≤ s+j-L)).trans_le h,
      (mono (by dsimp [s]; omega : j ≤ s+j-L)).trans h⟩
  have qE := forward s p.center.val hp.1
  let V := O ∩ ({z | atTime f s z ≠ ∞} ∩ ({z | T.r m < ‖orbitValue f s z‖} ∩
    ⋂ j ∈ Icc p.time s, {z | T.r p.label < ‖orbitValue f j z‖}))
  have hcont (n) := (analyticAt_orbitValue hf n (livep n)).continuousAt.norm
  have spike : T.r m < ‖orbitValue f s p.center.val‖ := by
    simpa [q,Dip.orbitValue,atTime] using (le_max_right ..).trans_lt (large 0).1
  have hV : V ∈ 𝓝 p.center.val := by
    have hfinite := (closed_prepoles f hf.continuous s).isOpen_compl.mem_nhds (livep s)
    have hs : {z | T.r m < ‖orbitValue f s z‖} ∈ 𝓝 p.center.val := (hcont s).tendsto (Ioi_mem_nhds spike)
    have hj : (⋂ j ∈ Icc p.time s, {z | T.r p.label < ‖orbitValue f j z‖}) ∈ 𝓝 p.center.val :=
      (Filter.biInter_mem (finite_Icc ..)).mpr fun j hj => (hcont j).tendsto (Ioi_mem_nhds (hp.2 j hj.1))
    exact inter_mem (hO.mem_nhds hpO) (inter_mem hfinite (inter_mem hs hj))
  have W : orbitValue f s '' V ∈ 𝓝 q := finite_iterate_openAt hf p.center.property livep s (image_mem_map hV)
  obtain ⟨w,⟨z,hz,ew⟩,t,i,hit,safe⟩ := T.land hf essential a qE
    (fun j => max_le ((le_max_left ..).trans (large j).1.le) (large j).2) W
  obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp hz.2.1
  have eqw : atTime f s z = (w : Sphere) := hv.symm.trans
    (congrArg OnePoint.some ((orbitValue_of_eq hv.symm).symm.trans ew))
  have evalue (n) : orbitValue f (s+n) z = orbitValue f n w :=
    congrArg (fun v : Sphere => v.elim 0 id) (atTime_add_of_eq eqw n)
  have landed := (atTime_add_of_eq eqw t).trans hit
  have zE := back (s+t) z _ landed (T.mem a i)
  let z' : PoleChasing.julia f := ⟨z,zE.1.2⟩
  let child : State (PoleChasing.julia f) := ⟨z',s+t,a⟩
  have ne : z ≠ p.center.val := by
    intro he
    have l := (le_max_left ..).trans_lt (large t).1
    rw [← shift,← he,orbitValue_of_eq landed] at l
    exact l.not_ge (T.upper a i).le
  refine ⟨child,s,⟨zE,?_⟩,rfl,?_,fun h => ne (congrArg Subtype.val h),st,Nat.le_add_right ..,?_,?_,?_⟩
  · intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show s+t ≤ n from hn)
    have e := congrArg (fun v : Sphere => v.elim 0 id) (atTime_add_of_eq landed j)
    change T.r a < ‖orbitValue f (s+t+j) z‖
    rw [show orbitValue f (s+t+j) z = _ from e]
    change T.r a < ‖orbitValue f j (T.pts a i)‖
    linarith [(T.lower a i j)]
  · change z' ∈ U
    rw [← eO]; exact hz.1
  · change m ≤ s+t; dsimp [s]; omega
  · change T.r (a+1) < rate (s+t-m)
    apply hN; dsimp [s]; omega
  · refine ⟨hz.2.2.1,?_,?_⟩
    · change ‖orbitValue f (s+t) z‖ < _
      rw [orbitValue_of_eq landed]; exact T.upper a i
    · intro n hn
      rcases le_total n s with h|h
      · exact (T.inc (min_le_left ..)).trans_lt (mem_iInter.mp (mem_iInter.mp hz.2.2.2 n) ⟨hn.1,h⟩)
      · have hst : n-s ≤ t := by have u := hn.2; change n ≤ s+t at u; omega
        change T.r (min p.label a) < ‖orbitValue f n z‖
        rw [← show s+(n-s)=n by omega,evalue]
        exact (T.inc (min_le_right ..)).trans_lt (safe _ hst)

end Escaping.Orbit
