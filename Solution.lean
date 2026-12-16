/- Sharp bounds for batched continuous measurements. -/
module

public import BasicResults.BorsukUlam
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
@[expose] public section
open Set Filter Topology Metric
noncomputable section
namespace Batch

/-- Scalar coordinates in a single batch. -/
abbrev V (d : ℕ) := Fin d → ℝ

/-- Number of potential winners in a comparison tournament. -/
def slots : List ℕ → ℕ
  | [] => 1
  | d :: ds => (d+1) * slots ds

variable {X I : Type*} [MetricSpace X]

/-- At every reply the next query may be chosen afresh. A branch wins
when its surviving inputs all lie in a single prescribed set. -/
def Wins (U : I → Set X) : List ℕ → Set X → Prop
  | [], K => ∃ i, K ⊆ U i
  | d :: ds, K => ∃ f : X → V d, Continuous f ∧
      ∀ t, Wins U ds (K ∩ f ⁻¹' {t})

/-- The nonadaptive analogue. -/
def Fixed (U : I → Set X) (k : ℕ) (K : Set X) : Prop :=
  ∃ g : X → V k, Continuous g ∧ ∀ z, ∃ i, K ∩ g ⁻¹' {z} ⊆ U i

theorem slots_pos (ds : List ℕ) : 0 < slots ds := by
  induction ds with
  | nil => simp [slots]
  | cons d ds ih => exact Nat.mul_pos (Nat.succ_pos d) ih

theorem slots_eq (ds : List ℕ) : slots ds = (ds.map (· + 1)).prod := by
  induction ds <;> simp_all [slots]

/-- Openness of the condition that all joint fibers above one first
reply admit an acceptable reconstruction. -/
theorem stable [Nonempty I] {d h : ℕ} {K : Set X} (hK : IsCompact K)
    {U : I → Set X} (ho : ∀ i, IsOpen (U i))
    {f : X → V d} (hf : Continuous f) {g : X → V h} (hg : Continuous g) :
    IsOpen {t | ∀ z, ∃ i, (K ∩ f ⁻¹' {t}) ∩ g ⁻¹' {z} ⊆ U i} := by
  let F : X → V d × V h := fun x => (f x, g x)
  have hc : Continuous F := hf.prodMk hg
  let B := ⋂ i, F '' (K \ U i)
  have hB : IsClosed B := isClosed_iInter fun i =>
    ((hK.inter_right (ho i).isClosed_compl).image hc).isClosed
  have he : {t | ∀ z, ∃ i, (K ∩ f ⁻¹' {t}) ∩ g ⁻¹' {z} ⊆ U i} =
      (f '' (K ∩ F ⁻¹' B))ᶜ := by
    ext t
    constructor
    · rintro ht ⟨x, ⟨hx,hb⟩, rfl⟩
      obtain ⟨i,hi⟩ := ht (g x)
      obtain ⟨y,⟨hy,hny⟩,he⟩ := mem_iInter.mp (show F x ∈ B from hb) i
      exact hny (hi ⟨⟨hy, congrArg Prod.fst he⟩, congrArg Prod.snd he⟩)
    · intro ht z
      by_contra! h
      have hb : (t,z) ∈ B := by
        apply mem_iInter.mpr
        intro i
        obtain ⟨x,⟨⟨hx, hxt⟩,hxz⟩,hxi⟩ := not_subset.mp (h i)
        exact ⟨x,⟨hx,hxi⟩,Prod.ext hxt hxz⟩
      -- A bad target point has a preimage as long as there is an index.
      obtain ⟨x,⟨hx,_⟩,he⟩ := mem_iInter.mp hb (Classical.arbitrary I)
      exact ht ⟨x,⟨hx, show F x ∈ B by rwa [he]⟩,congrArg Prod.fst he⟩
  rw [he]
  exact ((hK.inter_right (hB.preimage hc)).image hf).isClosed.isOpen_compl

/-- Among d+1 translates of a grid one avoids all the coordinate walls. -/
theorem grids (d : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ (A : Fin (d+1) → Set (V d)) (k : Fin (d+1) → V d → Fin d → ℤ),
      (∀ i, IsOpen (A i)) ∧ (∀ y, ∃ i, y ∈ A i) ∧
      (∀ i y, y ∈ A i → ∀ᶠ z in 𝓝 y, k i z = k i y) ∧
      ∀ i y z, k i y = k i z → dist y z < δ := by
  let s : Fin (d+1) → ℝ := fun i => (i.val : ℝ) / (d+1 : ℝ)
  have hp : (0 : ℝ) < d + 1 := by positivity
  have hs : Function.Injective s := by
    intro i j h
    apply Fin.ext
    have e : (i.val : ℝ) = j.val := (div_left_inj₀ hp.ne').mp h
    exact_mod_cast e
  let a := fun (i : Fin (d+1)) (y : V d) (j : Fin d) => y j / δ - s i
  let k := fun i y j => ⌊a i y j⌋
  let A := fun i => {y | ∀ j, (k i y j : ℝ) < a i y j}
  have localGrid (i) (y) (hy : y ∈ A i) :
      ∀ᶠ z in 𝓝 y, z ∈ A i ∧ k i z = k i y := by
    have he : ∀ᶠ z in 𝓝 y, ∀ j, (k i y j : ℝ) < a i z j ∧
        a i z j < (k i y j : ℝ) + 1 := by
      apply eventually_all.mpr
      intro j
      have hc : Continuous (fun z => a i z j) :=
        (((continuous_apply j) : Continuous (fun z : V d => z j)).div_const δ).sub (show Continuous (fun _ : V d => s i) from continuous_const)
      exact hc.continuousAt (Ioo_mem_nhds (hy j) (Int.lt_floor_add_one _))
    filter_upwards [he] with z hz
    have e : k i z = k i y :=
      funext fun j => Int.floor_eq_iff.mpr ⟨(hz j).1.le,(hz j).2⟩
    refine ⟨?_,e⟩
    change ∀ j, (k i z j : ℝ) < a i z j
    rw [e]
    exact fun j => (hz j).1
  refine ⟨A,k,fun i => isOpen_iff_mem_nhds.mpr fun y hy =>
    (localGrid i y hy).mono fun _ h => h.1, ?_,
    fun i y hy => (localGrid i y hy).mono fun _ h => h.2, ?_⟩
  · intro y
    by_contra! h
    have bad : ∀ i, ∃ j, Int.fract (y j / δ) = s i := by
      intro i
      have hn : ¬ ∀ j, (k i y j : ℝ) < a i y j := h i
      obtain ⟨j,hj⟩ := not_forall.mp hn
      have he := le_antisymm (not_lt.mp hj) (Int.floor_le (a i y j))
      have ee : y j / δ = s i + (k i y j : ℝ) := by
        change y j / δ - s i = (k i y j : ℝ) at he
        linarith
      refine ⟨j,?_⟩
      rw [ee, Int.fract_add_intCast, Int.fract_eq_self]
      exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,
        (div_lt_one hp).mpr (by exact_mod_cast i.isLt)⟩
    choose j hj using bad
    have inj : Function.Injective j := by
      intro i l he
      apply hs
      rw [← hj i, ← hj l, he]
    simpa using Fintype.card_le_of_injective j inj
  · intro i y z he
    apply (dist_pi_lt_iff hd).mpr
    intro j
    have h1 := Int.floor_le (a i y j)
    have h2 := Int.lt_floor_add_one (a i y j)
    have h3 := Int.floor_le (a i z j)
    have h4 := Int.lt_floor_add_one (a i z j)
    have e : ⌊a i y j⌋ = ⌊a i z j⌋ := congrFun he j
    rw [e] at h1 h2
    rw [Real.dist_eq, abs_lt]
    unfold a at h1 h2 h3 h4
    constructor
    · have h : (z j - y j) / δ < 1 := by rw [sub_div]; linarith
      have := (div_lt_iff₀ hd).mp h
      linarith
    · have h : (y j - z j) / δ < 1 := by rw [sub_div]; linarith
      simpa using (div_lt_iff₀ hd).mp h

/-- Paste a different continuation on each cell by extending a map
from the closed shrinking of a grid color. -/
theorem paste {d h : ℕ} {f : X → V d} (hf : Continuous f)
    {C : Set (V d)} (hc : IsClosed C) (k : V d → Fin d → ℤ)
    (hk : ∀ t ∈ C, ∀ᶠ z in 𝓝 t, k z = k t)
    (g : (Fin d → ℤ) → X → V h) (hg : ∀ j, Continuous (g j)) :
    ∃ G : X → V h, Continuous G ∧ ∀ x, f x ∈ C → G x = g (k (f x)) x := by
  let s := f ⁻¹' C
  let F : s → V h := fun x => g (k (f x)) x
  have cF : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have he := ((hf.comp (continuous_subtype_val (p := fun y => y ∈ s))).continuousAt
      (x := x)).eventually (hk (f x) x.property)
    apply ((hg (k (f x))).comp continuous_subtype_val).continuousAt.congr
    filter_upwards [he] with y hy
    change k (f y) = k (f x) at hy
    change g (k (f x)) y = g (k (f y)) y
    rw [hy]
  obtain ⟨G,he⟩ := ContinuousMap.exists_restrict_eq (hc.preimage hf)
    (⟨F,cF⟩ : C(s,V h))
  exact ⟨G,G.continuous,fun x hx => DFunLike.congr_fun he ⟨x,hx⟩⟩

/-- Flatten the current reading and the d+1 blocks. -/
theorem pack {d h : ℕ} {f : X → V d} (hf : Continuous f)
    {G : Fin (d+1) → X → V h} (hG : ∀ i, Continuous (G i)) :
    ∃ F : X → V (d + (d+1)*h), Continuous F ∧
      ∀ x y, F x = F y → f x = f y ∧ ∀ i, G i x = G i y := by
  let L := Fin d ⊕ Fin (d+1) × Fin h
  let e : L ≃ Fin (d + (d+1)*h) := Fintype.equivFinOfCardEq (by simp [L])
  let a : X → L → ℝ := fun x => Sum.elim (f x) (fun p => G p.1 x p.2)
  have ca : ∀ i, Continuous (fun x => a x i) := by
    rintro (j | ⟨i,j⟩)
    · exact (continuous_apply j).comp hf
    · exact (continuous_apply j).comp (hG i)
  refine ⟨fun x j => a x (e.symm j), continuous_pi fun j => ca _, ?_⟩
  intro x y he
  have eq (i : L) : a x i = a y i := by
    simpa only [e.symm_apply_apply] using congrFun he (e i)
  exact ⟨funext fun j => eq (.inl j), fun i => funext fun j => eq (.inr (i,j))⟩

/-- The compact comparison principle for an arbitrary open objective. -/
theorem compact_comparison [Nonempty I] {U : I → Set X} (ho : ∀ i, IsOpen (U i))
    (ds : List ℕ) {K : Set X} (hK : IsCompact K) (hw : Wins U ds K) :
    Fixed U (slots ds - 1) K := by
  classical
  induction ds generalizing K with
  | nil =>
    rw [Wins] at hw
    obtain ⟨i,hi⟩ := hw
    exact ⟨fun _ => 0, continuous_const, fun _ => ⟨i, inter_subset_left.trans hi⟩⟩
  | cons d ds ih =>
    rw [Wins] at hw
    obtain ⟨f,hf,hw⟩ := hw
    let h := slots ds - 1
    have H (t : V d) : Fixed U h (K ∩ f ⁻¹' {t}) :=
      ih (hK.inter_right (isClosed_singleton.preimage hf)) (hw t)
    unfold Fixed at H
    choose g hg good using H
    let O := fun r => {t | ∀ z, ∃ i, (K ∩ f ⁻¹' {t}) ∩ g r ⁻¹' {z} ⊆ U i}
    have hO : ∀ r, IsOpen (O r) := fun r => stable hK ho hf (hg r)
    obtain ⟨δ,hd,hδ⟩ := lebesgue_number_lemma_of_metric (hK.image hf) hO
      (fun t _ => mem_iUnion.mpr ⟨t,good t⟩)
    obtain ⟨A,k,ha,cov,loc,mesh⟩ := grids d hd
    obtain ⟨C,hC,hc,sub⟩ := exists_subset_iUnion_closed_subset
      (hK.image hf).isClosed ha (fun _ _ => Set.toFinite _)
      (fun t _ => mem_iUnion.mpr (cov t))
    have index (i : Fin (d+1)) (l : Fin d → ℤ) :
        ∃ r, ∀ t ∈ f '' K, k i t = l → t ∈ O r := by
      by_cases hwit : ∃ t ∈ f '' K, k i t = l
      · obtain ⟨y,hy,he⟩ := hwit
        obtain ⟨r,hr⟩ := hδ y hy
        exact ⟨r,fun t _ ht => hr (mem_ball.mpr (mesh i t y (ht.trans he.symm)))⟩
      · exact ⟨0,fun t ht e => (hwit ⟨t,ht,e⟩).elim⟩
    choose r hr using index
    have blocks (i : Fin (d+1)) := paste hf (hc i) (k i)
      (fun t ht => loc i t (sub i ht)) (fun l => g (r i l)) (fun _ => hg _)
    choose G hG agree using blocks
    obtain ⟨F,hF,recover⟩ := pack hf hG
    have count : slots (d :: ds) - 1 = d + (d+1)*h := by
      rw [slots, show slots ds = h+1 from (Nat.sub_add_cancel (slots_pos ds)).symm,
        Nat.mul_add, Nat.mul_one]
      omega
    rw [count]
    refine ⟨F,hF,fun z => ?_⟩
    by_cases hz : ∃ x ∈ K, F x = z
    · obtain ⟨x,hx,rfl⟩ := hz
      have hm : f x ∈ f '' K := mem_image_of_mem f hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hC hm)
      obtain ⟨u,hu⟩ := hr i _ _ hm rfl (G i x)
      refine ⟨u,?_⟩
      rintro y ⟨hy,he⟩
      obtain ⟨ef,eg⟩ := recover y x he
      apply hu
      refine ⟨⟨hy,ef⟩,?_⟩
      change g (r i (k i (f x))) y = G i x
      rw [← eg i, agree i y (ef.symm ▸ hi), ef]
    · refine ⟨Classical.arbitrary I, ?_⟩
      exact fun x hx => False.elim (hz ⟨x,hx.1,hx.2⟩)

/-- Application to recovery at any prescribed strict error tolerance.
Reading the decoder separately for each output allows arbitrary decoding. -/
theorem recovery {Y : Type*} [MetricSpace Y] [Nonempty Y]
    {K : Set X} (hK : IsCompact K) (S : X → Y) (hs : Continuous S)
    (ds : List ℕ) (r : ℝ)
    (ha : Wins (fun y => S ⁻¹' ball y r) ds K) :
    ∃ (f : X → V (slots ds - 1)) (decode : V (slots ds - 1) → Y),
      Continuous f ∧ ∀ x ∈ K, dist (S x) (decode (f x)) < r := by
  obtain ⟨f,hf,H⟩ := compact_comparison (fun y => isOpen_ball.preimage hs) ds hK ha
  choose D hD using H
  exact ⟨f,D,hf,fun x hx => hD (f x) ⟨hx,rfl⟩⟩

/-- A batch of d differences allows one choice among d+1 groups. -/
theorem select {d : ℕ} (a : Fin (d+1) → X → ℝ) (ha : ∀ i, Continuous (a i)) :
    ∃ f : X → V d, Continuous f ∧
      ∀ t, ∃ i, ∀ x, f x = t → ∀ j, a j x ≤ a i x := by
  let f : X → V d := fun x j => a j.castSucc x - a (Fin.last d) x
  refine ⟨f,continuous_pi fun j => (ha _).sub (ha _),fun t => ?_⟩
  let b : Fin (d+1) → ℝ := Fin.snoc t 0
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  refine ⟨i,fun x hx j => ?_⟩
  have hb (l : Fin (d+1)) : b l = a l x - a (Fin.last d) x := by
    refine Fin.lastCases ?_ (fun u => ?_) l
    · simp [b]
    · rw [show b u.castSucc = t u by simp [b], ← hx]
  have h := hi j (Finset.mem_univ _)
  rw [hb,hb] at h
  exact (sub_le_sub_iff_right _).mp h

/-- A comparison tournament can select a successful label whenever a
continuous positive certificate for at least one of the labels exists. -/
theorem tournament {U : I → Set X} (ds : List ℕ) {K : Set X}
    (a : Fin (slots ds) → X → ℝ) (ha : ∀ i, Continuous (a i))
    (ok : ∀ i, ∃ u, ∀ x ∈ K, 0 < a i x → x ∈ U u)
    (hit : ∀ x ∈ K, ∃ i, 0 < a i x) : Wins U ds K := by
  induction ds generalizing K with
  | nil =>
    let j : Fin (slots []) := ⟨0,slots_pos _⟩
    obtain ⟨u,hu⟩ := ok j
    rw [Wins]
    refine ⟨u,fun x hx => hu x hx ?_⟩
    obtain ⟨i,hi⟩ := hit x hx
    have e : i = j := by apply Fin.ext; have := i.isLt; simp [slots,j] at *; omega
    exact e ▸ hi
  | cons d ds ih =>
    let e : (Fin (d+1) × Fin (slots ds)) ≃ Fin (slots (d :: ds)) :=
      Fintype.equivFinOfCardEq (by simp [slots])
    have : NeZero (slots ds) := ⟨(slots_pos ds).ne'⟩
    let m : Fin (d+1) → X → ℝ := fun i x =>
      Finset.univ.sup' Finset.univ_nonempty (fun j => a (e (i,j)) x)
    have cm : ∀ i, Continuous (m i) := fun i =>
      Continuous.finset_sup'_apply Finset.univ_nonempty (fun j _ => ha (e (i,j)))
    obtain ⟨f,hf,h⟩ := select m cm
    rw [Wins]
    refine ⟨f,hf,fun t => ?_⟩
    obtain ⟨i,hi⟩ := h t
    refine ih (fun j => a (e (i,j))) (fun j => ha _) (fun j => ?_) ?_
    · obtain ⟨u,hu⟩ := ok (e (i,j))
      exact ⟨u,fun x hx => hu x hx.1⟩
    · rintro x ⟨hx,ht⟩
      obtain ⟨l,hl⟩ := hit x hx
      obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective l
      have hpos : 0 < m b x := lt_of_lt_of_le hl
        (Finset.le_sup' (fun j => a (e (b,j)) x) (Finset.mem_univ j))
      have hh := hpos.trans_le (hi x ht b)
      obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j => a (e (i,j)) x)
      exact ⟨j, lt_of_lt_of_eq hh hj⟩

open scoped RealInnerProductSpace
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- A positive spanning list of m+1 Euclidean vectors. -/
theorem spanning (m : ℕ) :
    ∃ v : Fin (m+1) → E m, ∀ x ∈ sphere (0 : E m) 1, ∃ i, 0 < ⟪x,v i⟫ := by
  let e : Fin m → E m := fun i => EuclideanSpace.single i 1
  let v : Fin (m+1) → E m := Fin.cons (-(∑ i, e i)) e
  refine ⟨v,fun x hx => ?_⟩
  have hn : ‖x‖ = 1 := by simpa [mem_sphere] using hx
  by_contra! h
  have hle (i : Fin m) : ⟪x,e i⟫ ≤ 0 := by simpa [v] using h i.succ
  have ht : 0 ≤ ∑ i, ⟪x,e i⟫ := by
    simpa [v,inner_neg_right,inner_sum] using h 0
  have zero : x = 0 := by
    ext i
    have hz : ⟪x,e i⟫ = 0 := by
      by_contra he
      have neg : ∑ j, ⟪x,e j⟫ < 0 :=
        Finset.sum_neg' (fun j _ => hle j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hle i) he⟩
      exact (not_lt.mpr ht) neg
    simpa [e,EuclideanSpace.inner_single_right] using hz
  simp [zero] at hn

/-- Uniform margin from a finite family by compactness. -/
theorem margin {n : ℕ} [NeZero n] {K : Set X} (hc : IsCompact K)
    (a : Fin n → X → ℝ) (ha : ∀ i, Continuous (a i))
    (hit : ∀ x ∈ K, ∃ i, 0 < a i x) :
    ∃ δ > 0, ∀ x ∈ K, ∃ i, δ ≤ a i x := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  let M := fun x => Finset.univ.sup' Finset.univ_nonempty (fun i => a i x)
  have cM : Continuous M := Continuous.finset_sup'_apply Finset.univ_nonempty
    (fun i _ => ha i)
  obtain ⟨y,hy,low⟩ := hc.exists_isMinOn h cM.continuousOn
  obtain ⟨j,hj⟩ := hit y hy
  have hm : 0 < M y := hj.trans_le (Finset.le_sup' (fun i => a i y) (Finset.mem_univ j))
  refine ⟨M y,hm,fun x hx => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => a i x)
  exact ⟨i,(low hx).trans_eq hi⟩

/-- A ball cover of the unit sphere with m+1 centers at a common radius below one. -/
theorem small_cover (m : ℕ) :
    ∃ (p : Fin (m+1) → E m) (r : ℝ), r < 1 ∧
      ∀ x ∈ sphere (0 : E m) 1, ∃ i, dist x (p i) < r := by
  obtain ⟨v,hv⟩ := spanning m
  have hc := isCompact_sphere (0 : E m) 1
  obtain ⟨δ,hd,hδ⟩ := margin hc (fun i x => ⟪x,v i⟫)
    (fun i => continuous_id.inner continuous_const) hv
  let t (i : Fin (m+1)) := δ / (‖v i‖ ^ 2 + 1)
  let p := fun i => t i • v i
  have hit : ∀ x ∈ sphere (0 : E m) 1, ∃ i, 0 < 1 - dist x (p i) := by
    intro x hx
    obtain ⟨i,hi⟩ := hδ x hx
    have hn : ‖x‖ = 1 := by simpa [mem_sphere] using hx
    have hp : 0 < t i := div_pos hd (by positivity)
    have he : t i * (‖v i‖ ^ 2 + 1) = δ := div_mul_cancel₀ _ (by positivity)
    have hh : dist x (p i) ^ 2 < 1 := by
      rw [dist_eq_norm, norm_sub_sq_real, hn]
      unfold p
      rw [inner_smul_right,norm_smul,Real.norm_of_nonneg hp.le]
      have hlt : t i * ‖v i‖ ^ 2 < 2 * ⟪x,v i⟫ := by linarith
      nlinarith [mul_lt_mul_of_pos_left hlt hp]
    exact ⟨i,by nlinarith [dist_nonneg (x := x) (y := p i)]⟩
  obtain ⟨η,hη,hh⟩ := margin hc (fun i x => 1 - dist x (p i))
    (fun i => continuous_const.sub (continuous_id.dist continuous_const)) hit
  refine ⟨p,1-η/2,by linarith,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := hh x hx
  exact ⟨i,by linarith⟩

/-- The same compact sphere witnesses failure of every smaller fixed
index. The winning radius is strictly less than the fixed lower bound. -/
theorem sharp (ds : List ℕ) {m : ℕ} (hm : slots ds = m+1) :
    (∃ r < (1 : ℝ), Wins (fun p : E m => ball p r) ds (sphere 0 1)) ∧
    ∀ k < m, ¬ Fixed (fun p : E m => ball p 1) k (sphere 0 1) := by
  constructor
  · obtain ⟨p,r,hr,hp⟩ := small_cover m
    let e := finCongr hm
    refine ⟨r,hr,tournament ds (fun i x => r - dist x (p (e i)))
      (fun i => continuous_const.sub (continuous_id.dist continuous_const)) ?_ ?_⟩
    · exact fun i => ⟨p (e i),fun x _ hx => mem_ball.mpr (sub_pos.mp hx)⟩
    · intro x hx
      obtain ⟨j,hj⟩ := hp x hx
      obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,sub_pos.mpr hj⟩
  · rintro k hk ⟨g,hg,h⟩
    have odd : Function.Odd (fun x => g x - g (-x)) := by
      intro x
      simp
    obtain ⟨x,hx,he⟩ := borsukUlam hk _ (hg.sub (hg.comp continuous_neg)).continuousOn odd
    have hxx : g x = g (-x) := sub_eq_zero.mp he
    have hn : ‖x‖ = 1 := by simpa [mem_sphere] using hx
    have hx' : -x ∈ sphere (0 : E m) 1 := by simpa [mem_sphere] using hn
    obtain ⟨p,hp⟩ := h (g x)
    have h1 : dist x p < 1 := hp ⟨hx,rfl⟩
    have h2 : dist (-x) p < 1 := hp ⟨hx',hxx.symm⟩
    have hh := dist_triangle x p (-x)
    rw [dist_comm p (-x),dist_eq_norm,sub_neg_eq_add,← two_smul ℝ x,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),hn] at hh
    linarith
end Batch
end
end
