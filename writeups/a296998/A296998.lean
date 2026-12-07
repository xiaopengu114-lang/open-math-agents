import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push

/-!
# OEIS A296998

The grid, predicate and count below match @bear20252026's definitions in
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a296998.lean.
The signed recurrence and numerator are from https://oeis.org/A296998.
In particular, every point of a forbidden triple lies on the same row or
column as the other two.
-/

open Finset
open scoped BigOperators Classical
open scoped PowerSeries

namespace OMA.S_oeis_a296998

set_option maxHeartbeats 4000000

abbrev Grid (n : ℕ) := Fin n × Fin n

def badTriple (n : ℕ) (p q r : Grid n) : Prop :=
  (p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    p.2 = q.2 ∧ q.2 = r.2 ∧ p.1.val + r.1.val = 2 * q.1.val) ∨
  (p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    p.1 = q.1 ∧ q.1 = r.1 ∧ p.2.val + r.2.val = 2 * q.2.val)

def good (n : ℕ) (s : Finset (Grid n)) : Prop :=
  s.card = 4 ∧ ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, ¬ badTriple n p q r

def subsets (n : ℕ) : Finset (Finset (Grid n)) :=
  (Finset.univ : Finset (Grid n)).powerset

noncomputable def a296998 (n : ℕ) : ℕ := ((subsets n).filter (good n)).card


section Counting

/-- A direction and the fixed coordinate of a line. -/
abbrev Line (n : ℕ) := Bool × Fin n

def point {n : ℕ} (l : Line n) (z : Fin n) : Grid n :=
  if l.1 then (l.2,z) else (z,l.2)

def coord {n : ℕ} (b : Bool) (p : Grid n) : Fin n :=
  if b then p.2 else p.1

@[simp] theorem coord_point {n : ℕ} (l : Line n) (z : Fin n) :
    coord l.1 (point l z) = z := by
  rcases l with ⟨b,k⟩
  cases b <;> rfl

def lineEmbedding {n : ℕ} (l : Line n) : Fin n ↪ Grid n :=
  ⟨point l, fun _ _ h => by simpa using congrArg (coord l.1) h⟩

def liftLine {n : ℕ} (l : Line n) (s : Finset (Fin n)) : Finset (Grid n) :=
  s.map (lineEmbedding l)

@[simp] theorem card_liftLine {n : ℕ} (l : Line n) (s : Finset (Fin n)) :
    (liftLine l s).card = s.card := Finset.card_map _

theorem mem_liftLine {n : ℕ} {l : Line n} {s : Finset (Fin n)} {p : Grid n} :
    p ∈ liftLine l s ↔ ∃ z ∈ s, point l z = p := Finset.mem_map

theorem point_two_lines {n : ℕ} {l m : Line n} {a b c d : Fin n}
    (ha : point l a = point m c) (hb : point l b = point m d) (hab : a ≠ b) :
    l = m := by
  obtain ⟨v,i⟩ := l
  obtain ⟨w,j⟩ := m
  cases v <;> cases w <;> simp [point, Prod.mk.injEq] at ha hb ⊢
  · exact ha.2
  · exact (hab (ha.1.trans hb.1.symm)).elim
  · exact (hab (ha.2.trans hb.2.symm)).elim
  · exact ha.1

theorem liftLine_subset {n : ℕ} (l : Line n) (s t : Finset (Fin n)) :
    liftLine l s ⊆ liftLine l t ↔ s ⊆ t := by
  simp [liftLine]

theorem liftLine_inj {n : ℕ} {l m : Line n} {s t : Finset (Fin n)}
    (hs : 2 ≤ s.card) (h : liftLine l s = liftLine m t) : l = m ∧ s = t := by
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp hs
  obtain ⟨c,_,hc⟩ := mem_liftLine.mp (h ▸ mem_liftLine.mpr ⟨a,ha,rfl⟩)
  obtain ⟨d,_,hd⟩ := mem_liftLine.mp (h ▸ mem_liftLine.mpr ⟨b,hb,rfl⟩)
  have e := point_two_lines hc.symm hd.symm hab
  subst m
  exact ⟨rfl, le_antisymm
    ((liftLine_subset l s t).mp h.le) ((liftLine_subset l t s).mp h.ge)⟩

def apIn {n : ℕ} (s : Finset (Fin n)) : Prop :=
  ∃ a b c : Fin n, a < b ∧ b < c ∧ a.val + c.val = 2*b.val ∧ s = {a,b,c}

def badSet {n : ℕ} (s : Finset (Grid n)) : Prop :=
  ∃ l u, apIn u ∧ s = liftLine l u

theorem triple_eq_lift {n : ℕ} (p q r : Grid n) :
    badTriple n p q r → badSet ({p,q,r} : Finset (Grid n)) := by
  rintro (⟨hpq,hpr,hqr,h₁,h₂,h⟩ | ⟨hpq,hpr,hqr,h₁,h₂,h⟩)
  · have hp : p.1 ≠ q.1 := fun e => hpq (Prod.ext e h₁)
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have hr : q.1 < r.1 := by change q.1.val < r.1.val; exact by omega
      refine ⟨(false,q.2), {p.1,q.1,r.1}, ⟨p.1,q.1,r.1,hlt,hr,h,rfl⟩, ?_⟩
      rcases p with ⟨px,py⟩
      rcases q with ⟨qx,qy⟩
      rcases r with ⟨rx,ry⟩
      simp_all [liftLine, lineEmbedding, point]
    · have hr : r.1 < q.1 := by change r.1.val < q.1.val; exact by omega
      refine ⟨(false,q.2), {r.1,q.1,p.1}, ⟨r.1,q.1,p.1,hr,hgt,by omega,rfl⟩, ?_⟩
      rcases p with ⟨px,py⟩
      rcases q with ⟨qx,qy⟩
      rcases r with ⟨rx,ry⟩
      ext x
      simp_all [liftLine, lineEmbedding, point]
      tauto
  · have hp : p.2 ≠ q.2 := fun e => hpq (Prod.ext h₁ e)
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have hr : q.2 < r.2 := by change q.2.val < r.2.val; exact by omega
      refine ⟨(true,q.1), {p.2,q.2,r.2}, ⟨p.2,q.2,r.2,hlt,hr,h,rfl⟩, ?_⟩
      rcases p with ⟨px,py⟩
      rcases q with ⟨qx,qy⟩
      rcases r with ⟨rx,ry⟩
      simp_all [liftLine, lineEmbedding, point]
    · have hr : r.2 < q.2 := by change r.2.val < q.2.val; exact by omega
      refine ⟨(true,q.1), {r.2,q.2,p.2}, ⟨r.2,q.2,p.2,hr,hgt,by omega,rfl⟩, ?_⟩
      rcases p with ⟨px,py⟩
      rcases q with ⟨qx,qy⟩
      rcases r with ⟨rx,ry⟩
      ext x
      simp_all [liftLine, lineEmbedding, point]
      tauto

theorem card_apIn {n : ℕ} {s : Finset (Fin n)} (h : apIn s) : s.card = 3 := by
  obtain ⟨a,b,c,hab,hbc,_,rfl⟩ := h
  simp [Finset.card_insert_of_notMem, hab.ne, hbc.ne, (hab.trans hbc).ne]

theorem liftTriple_bad {n : ℕ} (l : Line n) {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (h : a.val+c.val = 2*b.val) :
    badTriple n (point l a) (point l b) (point l c) := by
  rcases l with ⟨v,k⟩
  cases v
  · left
    simp [point, hab.ne, hbc.ne, (hab.trans hbc).ne, h]
  · right
    simp [point, hab.ne, hbc.ne, (hab.trans hbc).ne, h]

theorem badSet_iff {n : ℕ} {s : Finset (Grid n)} :
    (∃ t ⊆ s, badSet t) ↔ ∃ p ∈ s, ∃ q ∈ s, ∃ r ∈ s, badTriple n p q r := by
  constructor
  · rintro ⟨t,ht,l,u,⟨a,b,c,hab,hbc,h,rfl⟩,rfl⟩
    exact ⟨point l a, ht (mem_liftLine.mpr ⟨a, by simp, rfl⟩),
      point l b, ht (mem_liftLine.mpr ⟨b, by simp, rfl⟩),
      point l c, ht (mem_liftLine.mpr ⟨c, by simp, rfl⟩), liftTriple_bad _ hab hbc h⟩
  · rintro ⟨a,ha,b,hb,c,hc,h⟩
    refine ⟨{a,b,c}, ?_, triple_eq_lift _ _ _ h⟩
    simpa only [insert_subset_iff,singleton_subset_iff] using
      And.intro ha (And.intro hb hc)

end Counting


section OneDimension

theorem three_eq {n : ℕ} {a b c x y z : Fin n}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (eq : ({a,b,c} : Finset (Fin n)) = {x,y,z}) : a = x ∧ b = y ∧ c = z := by
  have h₁ : a = x ∨ a = y ∨ a = z := by
    have : a ∈ ({x,y,z} : Finset (Fin n)) := eq ▸ (by simp)
    simpa using this
  have h₂ : b = x ∨ b = y ∨ b = z := by
    have : b ∈ ({x,y,z} : Finset (Fin n)) := eq ▸ (by simp)
    simpa using this
  have h₃ : c = x ∨ c = y ∨ c = z := by
    have : c ∈ ({x,y,z} : Finset (Fin n)) := eq ▸ (by simp)
    simpa using this
  simp only [Fin.lt_def, ← Fin.val_inj] at *
  omega

theorem apIn_iff {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    apIn ({a,b,c} : Finset (Fin n)) ↔ a.val+c.val = 2*b.val := by
  constructor
  · rintro ⟨x,y,z,hxy,hyz,h,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := three_eq hab hbc hxy hyz e
    exact h
  · exact fun h => ⟨a,b,c,hab,hbc,h,rfl⟩

theorem four_sorted {n : ℕ} {s : Finset (Fin n)} (h : s.card = 4) :
    ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ s = {a,b,c,d} := by
  let f := s.orderEmbOfFin h
  refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide), f.strictMono (by decide),
    f.strictMono (by decide), ?_⟩
  rw [← Finset.image_orderEmbOfFin_univ s h]
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  change (∃ i, f i = x) ↔ x = f 0 ∨ x = f 1 ∨ x = f 2 ∨ x = f 3
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    all_goals exact ⟨_,rfl⟩

/-- Every three-element subset of a four-element set is one of four deletions. -/
theorem three_subsets {α : Type*} [DecidableEq α] {s t : Finset α}
    {a b c d : α} (hs : s = {a,b,c,d}) (h : s.card = 4) (ht : t ⊆ s) (hc : t.card = 3) :
    t = {a,b,c} ∨ t = {a,b,d} ∨ t = {a,c,d} ∨ t = {b,c,d} := by
  have hnot : ¬ s ⊆ t := fun e => by have := Finset.card_le_card e; omega
  simp only [hs, insert_subset_iff, singleton_subset_iff, not_and_or] at hnot
  rcases hnot with hn | hn | hn | hn
  · right; right; right
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      have := ht hx
      simp only [hs, mem_insert, mem_singleton] at this ⊢
      rcases this with rfl | h
      · exact (hn hx).elim
      · exact h
    · simpa [hc] using
        (show ({b,c,d} : Finset α).card ≤ 3 from (card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))
  · right; right; left
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      have := ht hx
      simp only [hs, mem_insert, mem_singleton] at this ⊢
      rcases this with h | rfl | h
      · exact Or.inl h
      · exact (hn hx).elim
      · exact Or.inr h
    · simpa [hc] using
        (show ({a,c,d} : Finset α).card ≤ 3 from (card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))
  · right; left
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      have := ht hx
      simp only [hs, mem_insert, mem_singleton] at this ⊢
      rcases this with h | h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact (hn hx).elim
      · exact Or.inr (Or.inr h)
    · simpa [hc] using
        (show ({a,b,d} : Finset α).card ≤ 3 from (card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))
  · left
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      have := ht hx
      simp only [hs, mem_insert, mem_singleton] at this ⊢
      rcases this with h | h | h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact (hn hx).elim
    · simpa [hc] using
        (show ({a,b,c} : Finset α).card ≤ 3 from (card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))

/-- The only possible two-AP shapes, described by their three gaps. -/
theorem double_ap_gaps {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    ((if u = v then 1 else 0) + (if u = v+w then 1 else 0) +
      (if u+v = w then 1 else 0) + (if v = w then 1 else 0) : ℕ) =
    if (u = v ∧ v = w) ∨ (u = v ∧ w = 2*v) ∨ (v = w ∧ u = 2*v) then 2
    else if u = v ∨ u = v+w ∨ u+v = w ∨ v = w then 1 else 0 := by
  split_ifs <;> omega

end OneDimension


section Patterns

/-- For difference d+1, the initial position has n-width*(d+1) choices. -/
abbrev Translation (n width : ℕ) :=
  Σ d : Fin n, Fin (n - width * (d.val+1))

def spanCount (n width : ℕ) : ℕ :=
  ∑ d : Fin n, (n - width * (d.val+1))

theorem card_translation (n width : ℕ) :
    Fintype.card (Translation n width) = spanCount n width := by
  simp [spanCount, Fintype.card_sigma]

/-- Coordinates of a translated and dilated one-dimensional shape. -/
def makeCoords {n width k : ℕ} (shape : Fin k → ℕ) (bound : ∀ i, shape i ≤ width)
    (t : Translation n width) (i : Fin k) : Fin n :=
  ⟨t.2.val + shape i * (t.1.val+1), by
    have h := t.2.isLt
    have h' := Nat.mul_le_mul_right (t.1.val+1) (bound i)
    omega⟩

theorem makeCoords_mono {n width k : ℕ} {shape : Fin k → ℕ}
    (h : StrictMono shape) (bound : ∀ i, shape i ≤ width) (t : Translation n width) :
    StrictMono (makeCoords shape bound t) := by
  intro i j hij
  change t.2.val + shape i * (t.1.val+1) < t.2.val + shape j * (t.1.val+1)
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (h hij) (by omega)) _

def makeSet {n width k : ℕ} (shape : Fin k → ℕ) (bound : ∀ i, shape i ≤ width)
    (t : Translation n width) : Finset (Fin n) :=
  univ.image (makeCoords shape bound t)

theorem card_makeSet {n width k : ℕ} {shape : Fin k → ℕ}
    (h : StrictMono shape) (bound : ∀ i, shape i ≤ width) (t : Translation n width) :
    (makeSet shape bound t).card = k := by
  simp [makeSet, Finset.card_image_of_injective _ (makeCoords_mono h bound t).injective]

theorem makeCoords_eq_of_makeSet_eq {n width width' k : ℕ} {p q : Fin k → ℕ}
    (hp : StrictMono p) (hq : StrictMono q) (bp : ∀ i, p i ≤ width)
    (bq : ∀ i, q i ≤ width') (s : Translation n width) (t : Translation n width')
    (h : makeSet p bp s = makeSet q bq t) :
    makeCoords p bp s = makeCoords q bq t := by
  let u := makeSet p bp s
  have hc : u.card = k := card_makeSet hp bp s
  calc
    _ = (u.orderEmbOfFin hc : Fin k → Fin n) := Finset.orderEmbOfFin_unique hc
      (fun i => by simp [u,makeSet]) (makeCoords_mono hp bp s)
    _ = _ := (Finset.orderEmbOfFin_unique hc
      (fun i => by change _ ∈ makeSet p bp s; rw [h]; simp [makeSet])
      (makeCoords_mono hq bq t)).symm

def patternFamily {n width k : ℕ} (p : Fin k → ℕ) (bp : ∀ i, p i ≤ width) :
    Finset (Finset (Grid n)) :=
  univ.image (fun lt : Line n × Translation n width => liftLine lt.1 (makeSet p bp lt.2))

theorem card_patternFamily {n width k : ℕ} {p : Fin k → ℕ}
    (hk : 2 ≤ k) (hp : StrictMono p) (bp : ∀ i, p i ≤ width) :
    (patternFamily (n := n) p bp).card = 2*n*spanCount n width := by
  classical
  have hinj : Function.Injective
      (fun lt : Line n × Translation n width => liftLine lt.1 (makeSet p bp lt.2)) := by
    rintro ⟨l,s⟩ ⟨m,t⟩ h
    obtain ⟨e,es⟩ := liftLine_inj (by rwa [card_makeSet hp]) h
    have ef := makeCoords_eq_of_makeSet_eq hp hp bp bp s t es
    let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    have hlt : p i < p j := hp (show i < j from by change 0 < 1; decide)
    have e0 := congrArg (fun f : Fin k → Fin n => (f i).val) ef
    have e1 := congrArg (fun f : Fin k → Fin n => (f j).val) ef
    change s.2.val + p i*(s.1.val+1) = t.2.val + p i*(t.1.val+1) at e0
    change s.2.val + p j*(s.1.val+1) = t.2.val + p j*(t.1.val+1) at e1
    have e2 : (p j - p i) * (s.1.val+1) = (p j - p i) * (t.1.val+1) := by
      rw [Nat.sub_mul, Nat.sub_mul]
      omega
    have ed := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p j-p i) e2
    have eD : s.1 = t.1 := Fin.ext (by omega)
    have eS : s.2.val = t.2.val := by
      have em := congrArg (fun d : ℕ => p i * d) ed
      omega
    apply Prod.ext e
    exact Sigma.ext eD (by cases s; cases t; dsimp at eD eS; subst_vars; exact heq_of_eq (Fin.ext eS))
  rw [patternFamily, Finset.card_image_of_injective _ hinj, card_univ,
    Fintype.card_prod, card_translation]
  simp [Fintype.card_prod]

end Patterns


section DoubleCounting

def selections (n k : ℕ) : Finset (Finset (Grid n)) :=
  univ.powersetCard k

noncomputable def banned (n : ℕ) : Finset (Finset (Grid n)) :=
  (selections n 3).filter badSet

noncomputable def contained {n : ℕ} (s : Finset (Grid n)) : Finset (Finset (Grid n)) :=
  (banned n).filter (· ⊆ s)

theorem mem_selections {n k : ℕ} {s : Finset (Grid n)} :
    s ∈ selections n k ↔ s.card = k := by simp [selections]

theorem card_badSet {n : ℕ} {t : Finset (Grid n)} (ht : badSet t) : t.card = 3 := by
  obtain ⟨l,u,hu,rfl⟩ := ht
  simpa using card_apIn hu

@[simp] theorem mem_banned {n : ℕ} {t : Finset (Grid n)} :
    t ∈ banned n ↔ badSet t := by
  simp only [banned,mem_filter,mem_selections]
  exact ⟨And.right, fun h => ⟨card_badSet h,h⟩⟩

@[simp] theorem mem_contained {n : ℕ} {s t : Finset (Grid n)} :
    t ∈ contained s ↔ badSet t ∧ t ⊆ s := by simp [contained]

theorem good_iff_card {n : ℕ} {s : Finset (Grid n)} :
    good n s ↔ s.card = 4 ∧ (contained s).card = 0 := by
  simp only [good, card_eq_zero, eq_empty_iff_forall_notMem, mem_contained]
  rw [show (∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, ¬badTriple n p q r) ↔
      ¬∃ p ∈ s, ∃ q ∈ s, ∃ r ∈ s, badTriple n p q r by push Not; rfl]
  rw [← badSet_iff]
  push Not
  tauto

theorem good_count (n : ℕ) :
    a296998 n = ((selections n 4).filter (fun s => (contained s).card = 0)).card := by
  unfold a296998
  congr 1
  ext s
  simp [subsets,good_iff_card,mem_selections]

theorem card_add_point {n : ℕ} {t : Finset (Grid n)} (ht : t.card = 3) :
    ((selections n 4).filter (t ⊆ ·)).card = n*n-3 := by
  classical
  have eq : ((selections n 4).filter (t ⊆ ·)) =
      (univ \ t).image (fun p => insert p t) := by
    ext s
    simp only [mem_filter, mem_selections, mem_image, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨hs,hts⟩
      have hd : (s \ t).card = 1 := by rw [card_sdiff_of_subset hts,hs,ht]
      obtain ⟨p,hp⟩ := card_eq_one.mp hd
      have hp' : p ∈ s \ t := by simp [hp]
      refine ⟨p, (mem_sdiff.mp hp').2, ?_⟩
      rw [← singleton_union, ← hp, sdiff_union_of_subset hts]
    · rintro ⟨p,hp,rfl⟩
      simp [card_insert_of_notMem hp, ht, subset_insert]
  rw [eq,card_image_of_injOn,card_sdiff_of_subset (subset_univ t),ht]
  · simp [Fintype.card_prod]
  · intro a ha b hb h
    change insert a t = insert b t at h
    have h' : a ∈ insert b t := h ▸ (mem_insert_self _ _)
    exact (mem_insert.mp h').resolve_right (mem_sdiff.mp ha).2

private theorem sum_const_one {α : Type*} (s : Finset α) : ∑ _x ∈ s, (1 : ℕ) = s.card := by simp

theorem marked_count (n : ℕ) :
    (∑ s ∈ selections n 4, (contained s).card) = (banned n).card*(n*n-3) := by
  classical
  simp only [contained, ← sum_const_one, sum_filter]
  rw [sum_comm]
  simp_rw [← sum_filter, sum_const_one]
  calc
    _ = ∑ _t ∈ banned n, (n*n-3) :=
      sum_congr rfl (fun t ht => card_add_point (card_badSet (mem_banned.mp ht)))
    _ = _ := by simp

theorem count_of_at_most_two (n : ℕ)
    (hmax : ∀ s ∈ selections n 4, (contained s).card ≤ 2) :
    a296998 n + (banned n).card*(n*n-3) =
      (n*n).choose 4 + ((selections n 4).filter (fun s => (contained s).card = 2)).card := by
  rw [good_count, ← marked_count]
  have htot : (selections n 4).card = (n*n).choose 4 := by
    simp [selections, card_powersetCard, Fintype.card_prod]
  rw [← htot]
  simp only [← sum_const_one, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  have h := hmax s hs
  rw [sum_const_one]
  split_ifs <;> omega

end DoubleCounting


section LineFamilies

open Matrix (cons_val_zero cons_val_succ)

/-- The image of the chosen coordinates is the whole set when their number is
its cardinality. -/
theorem image_univ_of_mem {n k : ℕ} {u : Finset (Fin n)} (f : Fin k → Fin n)
    (hs : u.card = k) (hf : StrictMono f) (hf' : ∀ i, f i ∈ u) :
    univ.image f = u := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hf' i
  · simp [card_image_of_injective _ hf.injective,hs]

theorem makeSet_exists {n width k : ℕ} (l : Line n) {p : Fin k → ℕ}
    (bp : ∀ i, p i ≤ width) (hp : StrictMono p) (last : Fin k) (hl : p last = width)
    (u : Finset (Fin n)) (hs : u.card = k) (f : Fin k → Fin n)
    (hm : ∀ i, f i ∈ u) (s d : ℕ) (hd : 0 < d) (hw : 1 ≤ width)
    (heq : ∀ i, (f i).val = s + p i*d) :
    liftLine l u ∈ patternFamily p bp := by
  have bound : s + width*d < n := by rw [← hl, ← heq]; exact (f last).isLt
  have dlt : d-1 < n := by
    have h := Nat.mul_le_mul_right d hw
    simp only [one_mul] at h
    omega
  let start : Translation n width :=
    ⟨⟨d-1,dlt⟩,⟨s, by dsimp; rwa [Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.lt_sub_iff_add_lt]⟩⟩
  have he : makeCoords p bp start = f := by
    funext i
    apply Fin.ext
    change s+p i*(d-1+1) = _
    rw [Nat.sub_add_cancel (by omega),heq]
  apply mem_image.mpr
  refine ⟨(l,start),mem_univ _,?_⟩
  rw [makeSet,he,image_univ_of_mem f hs (he ▸ makeCoords_mono hp bp start) hm]

def apOffsets : Fin 3 → ℕ := ![0,1,2]

@[simp] theorem apOffsets_mono : StrictMono apOffsets := by decide

theorem apOffsets_bound (i : Fin 3) : apOffsets i ≤ 2 := by
  fin_cases i <;> decide

noncomputable def apFamily (n : ℕ) : Finset (Finset (Grid n)) :=
  patternFamily apOffsets apOffsets_bound

@[simp] theorem card_apFamily (n : ℕ) :
    (apFamily n).card = 2*n*spanCount n 2 :=
  card_patternFamily (by decide) apOffsets_mono apOffsets_bound

def evenOffsets : Fin 4 → ℕ := ![0,1,2,3]

@[simp] theorem evenOffsets_mono : StrictMono evenOffsets := by decide

theorem evenOffsets_bound (i : Fin 4) : evenOffsets i ≤ 3 := by
  fin_cases i <;> decide

noncomputable def evenFamily (n : ℕ) : Finset (Finset (Grid n)) :=
  patternFamily evenOffsets evenOffsets_bound

@[simp] theorem card_evenFamily (n : ℕ) :
    (evenFamily n).card = 2*n*spanCount n 3 :=
  card_patternFamily (by decide) evenOffsets_mono evenOffsets_bound

def lateOffsets : Fin 4 → ℕ := ![0,1,2,4]

@[simp] theorem lateOffsets_mono : StrictMono lateOffsets := by decide

theorem lateOffsets_bound (i : Fin 4) : lateOffsets i ≤ 4 := by
  fin_cases i <;> decide

noncomputable def lateFamily (n : ℕ) : Finset (Finset (Grid n)) :=
  patternFamily lateOffsets lateOffsets_bound

@[simp] theorem card_lateFamily (n : ℕ) :
    (lateFamily n).card = 2*n*spanCount n 4 :=
  card_patternFamily (by decide) lateOffsets_mono lateOffsets_bound

def earlyOffsets : Fin 4 → ℕ := ![0,2,3,4]

@[simp] theorem earlyOffsets_mono : StrictMono earlyOffsets := by decide

theorem earlyOffsets_bound (i : Fin 4) : earlyOffsets i ≤ 4 := by
  fin_cases i <;> decide

noncomputable def earlyFamily (n : ℕ) : Finset (Finset (Grid n)) :=
  patternFamily earlyOffsets earlyOffsets_bound

@[simp] theorem card_earlyFamily (n : ℕ) :
    (earlyFamily n).card = 2*n*spanCount n 4 :=
  card_patternFamily (by decide) earlyOffsets_mono earlyOffsets_bound

theorem mem_apFamily {n : ℕ} {t : Finset (Grid n)} : t ∈ apFamily n ↔ badSet t := by
  constructor
  · intro ht
    obtain ⟨⟨l,s⟩,_,rfl⟩ := mem_image.mp ht
    let f := makeCoords apOffsets apOffsets_bound s
    have hf := makeCoords_mono apOffsets_mono apOffsets_bound s
    refine ⟨l, makeSet apOffsets apOffsets_bound s,
      ⟨f 0, f 1, f 2, hf (by decide), hf (by decide), ?_, ?_⟩, rfl⟩
    · change s.2.val+0*(s.1.val+1)+(s.2.val+2*(s.1.val+1)) = 2*(s.2.val+1*(s.1.val+1))
      omega
    · ext x
      simp only [makeSet,mem_image,mem_univ,true_and,mem_insert,mem_singleton]
      change (∃ i, f i = x) ↔ _
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp
      · rintro (rfl|rfl|rfl)
        all_goals exact ⟨_,rfl⟩
  · rintro ⟨l,u,⟨a,b,c,hab,hbc,h,rfl⟩,rfl⟩
    refine makeSet_exists l apOffsets_bound apOffsets_mono 2 rfl _ (card_apIn
      ⟨a,b,c,hab,hbc,h,rfl⟩) ![a,b,c] ?_ a.val (b.val-a.val) ?_ (by decide) ?_
    · intro i
      fin_cases i <;> simp
    · change a.val < b.val at hab
      omega
    · change a.val < b.val at hab
      intro i
      fin_cases i <;> simp [apOffsets] <;> omega

theorem banned_eq_apFamily (n : ℕ) : banned n = apFamily n := by
  ext t
  rw [mem_banned,mem_apFamily]

end LineFamilies


section Corrections

noncomputable def linearAPs {n : ℕ} (u : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (u.powersetCard 3).filter apIn

theorem contained_liftLine {n : ℕ} (l : Line n) (u : Finset (Fin n)) :
    (contained (liftLine l u)).card = (linearAPs u).card := by
  classical
  let emb : Finset (Fin n) ↪ Finset (Grid n) := ⟨liftLine l, fun s t e =>
    le_antisymm ((liftLine_subset l s t).mp e.le) ((liftLine_subset l t s).mp e.ge)⟩
  suffices e : contained (liftLine l u) = (linearAPs u).map emb by rw [e,card_map]
  ext t
  simp only [mem_contained,mem_map,linearAPs,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨m,w,hw,rfl⟩,sub⟩
    have hwcard := card_apIn hw
    obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < w.card)
    obtain ⟨x,_,hx⟩ := mem_liftLine.mp (sub (mem_liftLine.mpr ⟨a,ha,rfl⟩))
    obtain ⟨y,_,hy⟩ := mem_liftLine.mp (sub (mem_liftLine.mpr ⟨b,hb,rfl⟩))
    have hml : m = l := point_two_lines hx.symm hy.symm hab
    subst m
    exact ⟨w,⟨⟨(liftLine_subset l w u).mp sub,hwcard⟩,hw⟩,rfl⟩
  · rintro ⟨v,⟨⟨hv,_⟩,ha⟩,rfl⟩
    exact ⟨⟨l,v,ha,rfl⟩,(liftLine_subset l v u).mpr hv⟩

theorem two_banned_share_line {n : ℕ} {s : Finset (Grid n)}
    (hcard : s.card = 4) (h : 2 ≤ (contained s).card) :
    ∃ l u, s = liftLine l u := by
  obtain ⟨t,v,ht,hv,het⟩ := Finset.one_lt_card_iff.mp h
  obtain ⟨⟨l,x,hx,rfl⟩,hxs⟩ := mem_contained.mp ht
  obtain ⟨⟨m,y,hy,rfl⟩,hys⟩ := mem_contained.mp hv
  let t := liftLine l x
  let v := liftLine m y
  have htu : t ∪ v ⊆ s := union_subset hxs hys
  have hunion : (t ∪ v).card ≤ 4 := by simpa [hcard] using card_le_card htu
  have ht3 : t.card = 3 := by simp [t,card_apIn hx]
  have hv3 : v.card = 3 := by simp [v,card_apIn hy]
  have hbi := card_union_add_card_inter t v
  obtain ⟨p,q,hp,hq,hpq⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < (t∩v).card)
  obtain ⟨a,_,ha⟩ := mem_liftLine.mp (mem_inter.mp hp).1
  obtain ⟨b,_,hb⟩ := mem_liftLine.mp (mem_inter.mp hq).1
  obtain ⟨c,_,hc⟩ := mem_liftLine.mp (mem_inter.mp hp).2
  obtain ⟨d,_,hd⟩ := mem_liftLine.mp (mem_inter.mp hq).2
  have hne : a ≠ b := fun e => hpq (ha.symm.trans (e ▸ hb))
  have hlm := point_two_lines (ha.trans hc.symm) (hb.trans hd.symm) hne
  have htuv : (t ∪ v).card = 4 := by
    have hstrict : t ⊂ t ∪ v := by
      apply ssubset_of_subset_of_ne subset_union_left
      intro e
      have e' : v ⊆ t := e ▸ subset_union_right
      exact het (eq_of_subset_of_card_le e' (by omega)).symm
    have := card_lt_card hstrict
    omega
  have e : t∪v = s := eq_of_subset_of_card_le htu (by omega)
  subst m
  exact ⟨l,x∪y,by simpa [t,v,liftLine,Finset.map_union] using e.symm⟩

theorem linearAPs_of_sorted {n : ℕ} {a b c d : Fin n}
    (ha : a < b) (hb : b < c) (hc : c < d) :
    (linearAPs ({a,b,c,d} : Finset (Fin n))).card =
      ((if a.val+c.val = 2*b.val then 1 else 0) +
       (if a.val+d.val = 2*b.val then 1 else 0) +
       (if a.val+d.val = 2*c.val then 1 else 0) +
       (if b.val+d.val = 2*c.val then 1 else 0)) := by
  classical
  let f : Fin 4 → Finset (Fin n) := ![{a,b,c},{a,b,d},{a,c,d},{b,c,d}]
  have ab := ha.ne
  have ac := (ha.trans hb).ne
  have ad := (ha.trans (hb.trans hc)).ne
  have bc := hb.ne
  have bd := (hb.trans hc).ne
  have cd := hc.ne
  have eab := ab.symm
  have eac := ac.symm
  have ead := ad.symm
  have ebc := bc.symm
  have ebd := bd.symm
  have ecd := cd.symm
  have h4 : ({a,b,c,d} : Finset (Fin n)).card = 4 := by
    simp [card_insert_of_notMem, ab,ac,ad,bc,bd,cd]
  have inj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      have := fun x : Fin n => congrArg (fun s : Finset (Fin n) => x ∈ s) e
      first
      | simpa [f,ab,ac,ad,bc,bd,cd,eab,eac,ead,ebc,ebd,ecd] using this a
      | simpa [f,ab,ac,ad,bc,bd,cd,eab,eac,ead,ebc,ebd,ecd] using this b
      | simpa [f,ab,ac,ad,bc,bd,cd,eab,eac,ead,ebc,ebd,ecd] using this c
  have h (i : Fin 4) : (f i).card = 3 ∧ f i ⊆ ({a,b,c,d} : Finset (Fin n)) := by
    fin_cases i <;> simp [f,card_insert_of_notMem, ab,ac,ad,bc,bd,cd,
      insert_subset_iff,singleton_subset_iff]
  have eq : linearAPs ({a,b,c,d} : Finset (Fin n)) =
      (univ.filter (fun i => apIn (f i))).image f := by
    ext t
    simp only [linearAPs,mem_filter,mem_powersetCard,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨ht,htc⟩,hap⟩
      rcases three_subsets rfl h4 ht htc with h'|h'|h'|h'
      · exact ⟨0,show apIn {a,b,c} from h' ▸ hap,h'.symm⟩
      · exact ⟨1,show apIn {a,b,d} from h' ▸ hap,h'.symm⟩
      · exact ⟨2,show apIn {a,c,d} from h' ▸ hap,h'.symm⟩
      · exact ⟨3,show apIn {b,c,d} from h' ▸ hap,h'.symm⟩
    · rintro ⟨i,hap,rfl⟩
      exact ⟨⟨(h i).2,(h i).1⟩,hap⟩
  rw [eq,card_image_of_injective _ inj, ← sum_const_one, sum_filter]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  change (if apIn {a,b,c} then 1 else 0) + ((if apIn {a,b,d} then 1 else 0) +
    ((if apIn {a,c,d} then 1 else 0) + ((if apIn {b,c,d} then 1 else 0) + _))) = _
  simp only [Fin.sum_univ_zero, add_zero, apIn_iff ha hb, apIn_iff ha (hb.trans hc),
    apIn_iff (ha.trans hb) hc, apIn_iff hb hc, add_assoc]

theorem linearAPs_gaps {n : ℕ} {a b c d : Fin n}
    (ha : a < b) (hb : b < c) (hc : c < d) :
    let u := b.val-a.val
    let v := c.val-b.val
    let w := d.val-c.val
    (linearAPs ({a,b,c,d} : Finset (Fin n))).card =
    if (u = v ∧ v = w) ∨ (u = v ∧ w = 2*v) ∨ (v = w ∧ u = 2*v) then 2
    else if u = v ∨ u = v+w ∨ u+v = w ∨ v = w then 1 else 0 := by
  dsimp
  rw [linearAPs_of_sorted ha hb hc, ← double_ap_gaps (by omega) (by omega) (by omega)]
  simp only [show (a.val+c.val = 2*b.val) ↔ (b.val-a.val = c.val-b.val) by omega,
      show (a.val+d.val = 2*b.val) ↔ (b.val-a.val = c.val-b.val + (d.val-c.val)) by omega,
      show (a.val+d.val = 2*c.val) ↔ (b.val-a.val+(c.val-b.val) = d.val-c.val) by omega,
      show (b.val+d.val = 2*c.val) ↔ (c.val-b.val = d.val-c.val) by omega]

theorem max_two_banned {n : ℕ} {s : Finset (Grid n)} (h : s ∈ selections n 4) :
    (contained s).card ≤ 2 := by
  have hs := mem_selections.mp h
  by_cases htwo : 2 ≤ (contained s).card
  · obtain ⟨l,u,rfl⟩ := two_banned_share_line hs htwo
    obtain ⟨a,b,c,d,ha,hb,hc,rfl⟩ := four_sorted (by simpa using hs)
    rw [contained_liftLine,linearAPs_gaps ha hb hc]
    split_ifs <;> decide
  · omega

end Corrections


section CountFormula

noncomputable def repeats (n : ℕ) : Finset (Finset (Grid n)) :=
  (selections n 4).filter (fun s => (contained s).card = 2)

theorem sorted_image4 {n width : ℕ} {p : Fin 4 → ℕ} (bp : ∀ i, p i ≤ width)
    (t : Translation n width) :
    let f := makeCoords p bp t
    makeSet p bp t = {f 0,f 1,f 2,f 3} := by
  dsimp
  ext x
  simp only [makeSet,mem_image,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    all_goals exact ⟨_,rfl⟩

theorem even_repeats {n : ℕ} : evenFamily n ⊆ repeats n := by
  intro s hs
  obtain ⟨⟨l,t⟩,_,rfl⟩ := mem_image.mp hs
  let f := makeCoords evenOffsets evenOffsets_bound t
  have hm := makeCoords_mono evenOffsets_mono evenOffsets_bound t
  change liftLine l (makeSet evenOffsets evenOffsets_bound t) ∈ repeats n
  refine mem_filter.mpr ⟨mem_selections.mpr (by rw [card_liftLine,card_makeSet evenOffsets_mono]),?_⟩
  rw [contained_liftLine,sorted_image4]
  rw [linearAPs_gaps (hm (by decide : (0 : Fin 4) < 1)) (hm (by decide : (1 : Fin 4) < 2))
    (hm (by decide : (2 : Fin 4) < 3))]
  have e0 : (makeCoords evenOffsets evenOffsets_bound t 0).val =
      t.2.val+0*(t.1.val+1) := rfl
  have e1 : (makeCoords evenOffsets evenOffsets_bound t 1).val =
      t.2.val+1*(t.1.val+1) := rfl
  have e2 : (makeCoords evenOffsets evenOffsets_bound t 2).val =
      t.2.val+2*(t.1.val+1) := rfl
  have e3 : (makeCoords evenOffsets evenOffsets_bound t 3).val =
      t.2.val+3*(t.1.val+1) := rfl
  simp only [e0,e1,e2,e3]
  split_ifs <;> omega

theorem late_repeats {n : ℕ} : lateFamily n ⊆ repeats n := by
  intro s hs
  obtain ⟨⟨l,t⟩,_,rfl⟩ := mem_image.mp hs
  let f := makeCoords lateOffsets lateOffsets_bound t
  have hm := makeCoords_mono lateOffsets_mono lateOffsets_bound t
  change liftLine l (makeSet lateOffsets lateOffsets_bound t) ∈ repeats n
  refine mem_filter.mpr ⟨mem_selections.mpr (by rw [card_liftLine,card_makeSet lateOffsets_mono]),?_⟩
  rw [contained_liftLine,sorted_image4]
  rw [linearAPs_gaps (hm (by decide : (0 : Fin 4) < 1)) (hm (by decide : (1 : Fin 4) < 2))
    (hm (by decide : (2 : Fin 4) < 3))]
  have e0 : (makeCoords lateOffsets lateOffsets_bound t 0).val =
      t.2.val+0*(t.1.val+1) := rfl
  have e1 : (makeCoords lateOffsets lateOffsets_bound t 1).val =
      t.2.val+1*(t.1.val+1) := rfl
  have e2 : (makeCoords lateOffsets lateOffsets_bound t 2).val =
      t.2.val+2*(t.1.val+1) := rfl
  have e3 : (makeCoords lateOffsets lateOffsets_bound t 3).val =
      t.2.val+4*(t.1.val+1) := rfl
  simp only [e0,e1,e2,e3]
  split_ifs <;> omega

theorem early_repeats {n : ℕ} : earlyFamily n ⊆ repeats n := by
  intro s hs
  obtain ⟨⟨l,t⟩,_,rfl⟩ := mem_image.mp hs
  let f := makeCoords earlyOffsets earlyOffsets_bound t
  have hm := makeCoords_mono earlyOffsets_mono earlyOffsets_bound t
  change liftLine l (makeSet earlyOffsets earlyOffsets_bound t) ∈ repeats n
  refine mem_filter.mpr ⟨mem_selections.mpr (by rw [card_liftLine,card_makeSet earlyOffsets_mono]),?_⟩
  rw [contained_liftLine,sorted_image4]
  rw [linearAPs_gaps (hm (by decide : (0 : Fin 4) < 1)) (hm (by decide : (1 : Fin 4) < 2))
    (hm (by decide : (2 : Fin 4) < 3))]
  have e0 : (makeCoords earlyOffsets earlyOffsets_bound t 0).val =
      t.2.val+0*(t.1.val+1) := rfl
  have e1 : (makeCoords earlyOffsets earlyOffsets_bound t 1).val =
      t.2.val+2*(t.1.val+1) := rfl
  have e2 : (makeCoords earlyOffsets earlyOffsets_bound t 2).val =
      t.2.val+3*(t.1.val+1) := rfl
  have e3 : (makeCoords earlyOffsets earlyOffsets_bound t 3).val =
      t.2.val+4*(t.1.val+1) := rfl
  simp only [e0,e1,e2,e3]
  split_ifs <;> omega

theorem repeats_eq_union (n : ℕ) : repeats n = evenFamily n ∪ lateFamily n ∪ earlyFamily n := by
  classical
  apply le_antisymm
  · intro s hs
    have hs' := mem_filter.mp hs
    have hs4 : s.card = 4 := mem_selections.mp hs'.1
    obtain ⟨l,u,rfl⟩ := two_banned_share_line hs4 (by omega : 2 ≤ (contained s).card)
    have hu4 : u.card = 4 := by simpa using hs4
    have hcount := hs'.2
    obtain ⟨a,b,c,d,ha,hb,hc,rfl⟩ := four_sorted hu4
    rw [contained_liftLine,linearAPs_gaps ha hb hc] at hcount
    have hp : (b.val-a.val = c.val-b.val ∧ c.val-b.val = d.val-c.val) ∨
        (b.val-a.val = c.val-b.val ∧ d.val-c.val = 2*(c.val-b.val)) ∨
        (c.val-b.val = d.val-c.val ∧ b.val-a.val = 2*(c.val-b.val)) := by
      split_ifs at hcount <;> omega
    simp only [mem_union]
    rcases hp with h|h|h
    · left; left
      refine makeSet_exists l evenOffsets_bound evenOffsets_mono 3 rfl _ hu4 ![a,b,c,d]
        ?_ a.val (c.val-b.val) (by omega) (by decide) ?_
      · intro j
        fin_cases j <;> simp
      · intro j
        fin_cases j <;> simp [evenOffsets] <;> omega
    · left; right
      refine makeSet_exists l lateOffsets_bound lateOffsets_mono 3 rfl _ hu4 ![a,b,c,d]
        ?_ a.val (c.val-b.val) (by omega) (by decide) ?_
      · intro j
        fin_cases j <;> simp
      · intro j
        fin_cases j <;> simp [lateOffsets] <;> omega
    · right
      refine makeSet_exists l earlyOffsets_bound earlyOffsets_mono 3 rfl _ hu4 ![a,b,c,d]
        ?_ a.val (c.val-b.val) (by omega) (by decide) ?_
      · intro j
        fin_cases j <;> simp
      · intro j
        fin_cases j <;> simp [earlyOffsets] <;> omega
  · exact union_subset (union_subset even_repeats late_repeats) early_repeats


theorem even_late_disjoint (n : ℕ) : Disjoint (evenFamily n) (lateFamily n) := by
  refine Finset.disjoint_left.mpr ?_
  intro s hs ht
  obtain ⟨⟨l,a⟩,_,rfl⟩ := mem_image.mp hs
  obtain ⟨⟨m,b⟩,_,e⟩ := mem_image.mp ht
  obtain ⟨_,eh⟩ := liftLine_inj (by rw [card_makeSet lateOffsets_mono]; decide) e
  have ef := makeCoords_eq_of_makeSet_eq lateOffsets_mono evenOffsets_mono
    lateOffsets_bound evenOffsets_bound b a eh
  have e0 := congrArg (fun f : Fin 4 → Fin n => (f 0).val) ef
  change b.2.val + 0*(b.1.val+1) = a.2.val + 0*(a.1.val+1) at e0
  have e1 := congrArg (fun f : Fin 4 → Fin n => (f 1).val) ef
  change b.2.val + 1*(b.1.val+1) = a.2.val + 1*(a.1.val+1) at e1
  have e2 := congrArg (fun f : Fin 4 → Fin n => (f 2).val) ef
  change b.2.val + 2*(b.1.val+1) = a.2.val + 2*(a.1.val+1) at e2
  have e3 := congrArg (fun f : Fin 4 → Fin n => (f 3).val) ef
  change b.2.val + 4*(b.1.val+1) = a.2.val + 3*(a.1.val+1) at e3
  omega

theorem even_early_disjoint (n : ℕ) : Disjoint (evenFamily n) (earlyFamily n) := by
  refine Finset.disjoint_left.mpr ?_
  intro s hs ht
  obtain ⟨⟨l,a⟩,_,rfl⟩ := mem_image.mp hs
  obtain ⟨⟨m,b⟩,_,e⟩ := mem_image.mp ht
  obtain ⟨_,eh⟩ := liftLine_inj (by rw [card_makeSet earlyOffsets_mono]; decide) e
  have ef := makeCoords_eq_of_makeSet_eq earlyOffsets_mono evenOffsets_mono
    earlyOffsets_bound evenOffsets_bound b a eh
  have e0 := congrArg (fun f : Fin 4 → Fin n => (f 0).val) ef
  change b.2.val + 0*(b.1.val+1) = a.2.val + 0*(a.1.val+1) at e0
  have e1 := congrArg (fun f : Fin 4 → Fin n => (f 1).val) ef
  change b.2.val + 2*(b.1.val+1) = a.2.val + 1*(a.1.val+1) at e1
  have e2 := congrArg (fun f : Fin 4 → Fin n => (f 2).val) ef
  change b.2.val + 3*(b.1.val+1) = a.2.val + 2*(a.1.val+1) at e2
  have e3 := congrArg (fun f : Fin 4 → Fin n => (f 3).val) ef
  change b.2.val + 4*(b.1.val+1) = a.2.val + 3*(a.1.val+1) at e3
  omega

theorem late_early_disjoint (n : ℕ) : Disjoint (lateFamily n) (earlyFamily n) := by
  refine Finset.disjoint_left.mpr ?_
  intro s hs ht
  obtain ⟨⟨l,a⟩,_,rfl⟩ := mem_image.mp hs
  obtain ⟨⟨m,b⟩,_,e⟩ := mem_image.mp ht
  obtain ⟨_,eh⟩ := liftLine_inj (by rw [card_makeSet earlyOffsets_mono]; decide) e
  have ef := makeCoords_eq_of_makeSet_eq earlyOffsets_mono lateOffsets_mono
    earlyOffsets_bound lateOffsets_bound b a eh
  have e0 := congrArg (fun f : Fin 4 → Fin n => (f 0).val) ef
  change b.2.val + 0*(b.1.val+1) = a.2.val + 0*(a.1.val+1) at e0
  have e1 := congrArg (fun f : Fin 4 → Fin n => (f 1).val) ef
  change b.2.val + 2*(b.1.val+1) = a.2.val + 1*(a.1.val+1) at e1
  have e2 := congrArg (fun f : Fin 4 → Fin n => (f 2).val) ef
  change b.2.val + 3*(b.1.val+1) = a.2.val + 2*(a.1.val+1) at e2
  have e3 := congrArg (fun f : Fin 4 → Fin n => (f 3).val) ef
  change b.2.val + 4*(b.1.val+1) = a.2.val + 4*(a.1.val+1) at e3
  omega

theorem card_repeats (n : ℕ) :
    (repeats n).card = 2*n*(spanCount n 3+2*spanCount n 4) := by
  classical
  rw [repeats_eq_union,card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨even_early_disjoint n,late_early_disjoint n⟩),card_union_of_disjoint (even_late_disjoint n),
    card_evenFamily,card_lateFamily,card_earlyFamily]
  ring

/-- Exact count from the published four-point placement definition. All overlap
corrections are the three classified four-point patterns. -/
theorem a296998_count (n : ℕ) :
    a296998 n + 2*n*spanCount n 2*(n*n-3) =
      (n*n).choose 4 + 2*n*(spanCount n 3+2*spanCount n 4) := by
  have h := count_of_at_most_two n (fun _ => max_two_banned)
  change a296998 n + (banned n).card*(n*n-3) =
    (n*n).choose 4 + (repeats n).card at h
  rw [banned_eq_apFamily,card_apFamily,card_repeats] at h
  exact h

end CountFormula


open PowerSeries (X)

/-- The signed right-hand side, with lag indices in `ℕ` and values in `ℤ`. -/
def rhs (f : ℕ → ℤ) (n : ℕ) : ℤ :=
    3 * f (n - 1) - f (n - 2) - 3 * f (n - 3) + f (n - 4) - 3 * f (n - 5) + 8 * f (n
    - 6) - 2 * f (n - 8) - 2 * f (n - 9) - 10 * f (n - 10) + 10 * f (n - 11) + 2 * f (n
    - 12) + 2 * f (n - 13) - 8 * f (n - 15) + 3 * f (n - 16) - f (n - 17) + 3 * f (n
    - 18) + f (n - 19) - 3 * f (n - 20) + f (n - 21)

/-- Twenty-four times the quasi-polynomial for the count. -/
def scaledAt (t : ℤ) (r : ℕ) : ℤ :=
  t^8 - 6*t^6 - 12*t^5 + 35*t^4 + 56*t^3 - 150*t^2
    + (if r % 2 = 1 then -12*t^3 + 72*t else 0)
    + (if r % 3 = 0 then 0 else 16*t)
    + (if r % 4 = 2 then 48*t else 0)

def scaled (n : ℕ) : ℤ := scaledAt n n

private theorem scaled_shift (q s : ℕ) :
    scaled (12*q+s) = scaledAt (12*(q : ℤ)+(s : ℤ)) s := by
  unfold scaled scaledAt
  push_cast
  rw [show (12*q+s)%2 = s%2 by omega,
      show (12*q+s)%3 = s%3 by omega,
      show (12*q+s)%4 = s%4 by omega]

/-- For each residue modulo 12, the recurrence is a polynomial identity in the
arbitrary quotient. The three indices before this parametrization starts are
checked by kernel computation. -/
private theorem scaled_rec (n : ℕ) (hn : 21 ≤ n) : scaled n = rhs scaled n := by
  by_cases h : n < 24
  · interval_cases n <;> decide
  · let q := (n-24) / 12
    let r := (n-24) % 12
    have hn' : n = 12*q+(24+r) := by dsimp [q, r]; omega
    have hr : r < 12 := Nat.mod_lt _ (by decide)
    clear_value q r
    rw [hn']
    unfold rhs
    rw [show 12*q+(24+r)-1 = 12*q+(24+r-1) by omega]
    rw [show 12*q+(24+r)-2 = 12*q+(24+r-2) by omega]
    rw [show 12*q+(24+r)-3 = 12*q+(24+r-3) by omega]
    rw [show 12*q+(24+r)-4 = 12*q+(24+r-4) by omega]
    rw [show 12*q+(24+r)-5 = 12*q+(24+r-5) by omega]
    rw [show 12*q+(24+r)-6 = 12*q+(24+r-6) by omega]
    rw [show 12*q+(24+r)-8 = 12*q+(24+r-8) by omega]
    rw [show 12*q+(24+r)-9 = 12*q+(24+r-9) by omega]
    rw [show 12*q+(24+r)-10 = 12*q+(24+r-10) by omega]
    rw [show 12*q+(24+r)-11 = 12*q+(24+r-11) by omega]
    rw [show 12*q+(24+r)-12 = 12*q+(24+r-12) by omega]
    rw [show 12*q+(24+r)-13 = 12*q+(24+r-13) by omega]
    rw [show 12*q+(24+r)-15 = 12*q+(24+r-15) by omega]
    rw [show 12*q+(24+r)-16 = 12*q+(24+r-16) by omega]
    rw [show 12*q+(24+r)-17 = 12*q+(24+r-17) by omega]
    rw [show 12*q+(24+r)-18 = 12*q+(24+r-18) by omega]
    rw [show 12*q+(24+r)-19 = 12*q+(24+r-19) by omega]
    rw [show 12*q+(24+r)-20 = 12*q+(24+r-20) by omega]
    rw [show 12*q+(24+r)-21 = 12*q+(24+r-21) by omega]
    simp only [scaled_shift]
    interval_cases r <;> norm_num [scaledAt] <;> ring

/-- Barker's generating-function denominator. -/
noncomputable def denominator : ℤ⟦X⟧ := (1-X)^9 * (1+X)^4 * (1+X^2)^2 * (1+X+X^2)^2

/-- Barker's generating-function numerator, including its initial factor `X²`. -/
noncomputable def numerator : ℤ⟦X⟧ :=
    (PowerSeries.C 1 * X ^ 2) + (PowerSeries.C 87 * X ^ 3) + (PowerSeries.C 1351 * X ^ 4)
    + (PowerSeries.C 7043 * X ^ 5) + (PowerSeries.C 23072 * X ^ 6)
    + (PowerSeries.C 52978 * X ^ 7) + (PowerSeries.C 95887 * X ^ 8)
    + (PowerSeries.C 138345 * X ^ 9) + (PowerSeries.C 166488 * X ^ 10)
    + (PowerSeries.C 164998 * X ^ 11) + (PowerSeries.C 137795 * X ^ 12)
    + (PowerSeries.C 94181 * X ^ 13) + (PowerSeries.C 52940 * X ^ 14)
    + (PowerSeries.C 23010 * X ^ 15) + (PowerSeries.C 7601 * X ^ 16)
    + (PowerSeries.C 1647 * X ^ 17) + (PowerSeries.C 251 * X ^ 18)
    + (PowerSeries.C 15 * X ^ 19) - (PowerSeries.C 10 * X ^ 20)

def series (f : ℕ → ℤ) : ℤ⟦X⟧ := PowerSeries.mk f

private theorem denominator_expand : denominator =
    1 - (PowerSeries.C 3 * X ^ 1) + (PowerSeries.C 1 * X ^ 2) + (PowerSeries.C 3 * X ^ 3)
    - (PowerSeries.C 1 * X ^ 4) + (PowerSeries.C 3 * X ^ 5) - (PowerSeries.C 8 * X ^ 6)
    + (PowerSeries.C 2 * X ^ 8) + (PowerSeries.C 2 * X ^ 9) + (PowerSeries.C 10 * X ^ 10)
    - (PowerSeries.C 10 * X ^ 11) - (PowerSeries.C 2 * X ^ 12) - (PowerSeries.C 2 * X ^ 13)
    + (PowerSeries.C 8 * X ^ 15) - (PowerSeries.C 3 * X ^ 16) + (PowerSeries.C 1 * X ^ 17)
    - (PowerSeries.C 3 * X ^ 18) - (PowerSeries.C 1 * X ^ 19) + (PowerSeries.C 3 * X ^ 20)
    - (PowerSeries.C 1 * X ^ 21)
    := by
  simp only [denominator,map_one,map_ofNat]
  ring

private theorem coeff_smul_shift (f : ℤ⟦X⟧) (n k : ℕ) (c : ℤ) :
    PowerSeries.coeff n ((PowerSeries.C c * X^k) * f) =
      if k ≤ n then c * PowerSeries.coeff (n-k) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split <;> simp_all

private theorem coeff_mul_denominator (f : ℕ → ℤ) (n : ℕ) (hn : 21 ≤ n) :
    PowerSeries.coeff n (denominator * series f) = f n - rhs f n := by
  rw [denominator_expand]
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub, coeff_smul_shift, series,
    PowerSeries.coeff_mk, rhs]
  rw [if_pos (show 1 ≤ n by omega)]
  rw [if_pos (show 2 ≤ n by omega)]
  rw [if_pos (show 3 ≤ n by omega)]
  rw [if_pos (show 4 ≤ n by omega)]
  rw [if_pos (show 5 ≤ n by omega)]
  rw [if_pos (show 6 ≤ n by omega)]
  rw [if_pos (show 8 ≤ n by omega)]
  rw [if_pos (show 9 ≤ n by omega)]
  rw [if_pos (show 10 ≤ n by omega)]
  rw [if_pos (show 11 ≤ n by omega)]
  rw [if_pos (show 12 ≤ n by omega)]
  rw [if_pos (show 13 ≤ n by omega)]
  rw [if_pos (show 15 ≤ n by omega)]
  rw [if_pos (show 16 ≤ n by omega)]
  rw [if_pos (show 17 ≤ n by omega)]
  rw [if_pos (show 18 ≤ n by omega)]
  rw [if_pos (show 19 ≤ n by omega)]
  rw [if_pos (show 20 ≤ n by omega)]
  rw [if_pos (show 21 ≤ n by omega)]
  ring

private theorem numerator_zero (n : ℕ) (hn : 21 ≤ n) :
    PowerSeries.coeff n numerator = 0 := by
  unfold numerator
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rw [if_neg (show n ≠ 2 by omega)]
  rw [if_neg (show n ≠ 3 by omega)]
  rw [if_neg (show n ≠ 4 by omega)]
  rw [if_neg (show n ≠ 5 by omega)]
  rw [if_neg (show n ≠ 6 by omega)]
  rw [if_neg (show n ≠ 7 by omega)]
  rw [if_neg (show n ≠ 8 by omega)]
  rw [if_neg (show n ≠ 9 by omega)]
  rw [if_neg (show n ≠ 10 by omega)]
  rw [if_neg (show n ≠ 11 by omega)]
  rw [if_neg (show n ≠ 12 by omega)]
  rw [if_neg (show n ≠ 13 by omega)]
  rw [if_neg (show n ≠ 14 by omega)]
  rw [if_neg (show n ≠ 15 by omega)]
  rw [if_neg (show n ≠ 16 by omega)]
  rw [if_neg (show n ≠ 17 by omega)]
  rw [if_neg (show n ≠ 18 by omega)]
  rw [if_neg (show n ≠ 19 by omega)]
  rw [if_neg (show n ≠ 20 by omega)]
  simp


section ClosedForm

/-- Sum the available translations over all positive common differences. -/
theorem spanCount_scaled (n k : ℕ) (hk : 0 < k) :
    2*(k : ℤ)*(spanCount n k : ℤ) =
      (n : ℤ)^2 - k*(n : ℤ) + ((n%k : ℕ) : ℤ)*(k-((n%k : ℕ) : ℤ)) := by
  let q := n / k
  let r := n % k
  have hq : q ≤ n := Nat.div_le_self _ _
  have e : spanCount n k = ∑ d ∈ range q, (n-k*(d+1)) := by
    calc
      _ = ∑ d ∈ range n, (n-k*(d+1)) :=
        Fin.sum_univ_eq_sum_range (fun d : ℕ => n-k*(d+1)) n
      _ = _ := by
        symm
        apply sum_subset (range_mono hq)
        intro d _ hd
        have hd' : q ≤ d := by simpa using hd
        have h' : n < (d+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_of_le hd')
        rw [mul_comm k]
        exact Nat.sub_eq_zero_of_le h'.le
  have he : (spanCount n k : ℤ) = ∑ d ∈ range q, ((n : ℤ)-k*((d : ℤ)+1)) := by
    rw [e,Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    have h : (i+1)*k ≤ n := (Nat.le_div_iff_mul_le hk).mp (by
      simpa only [mem_range,Nat.succ_le_iff] using hi)
    rw [Nat.cast_sub (by simpa [mul_comm] using h)]
    push_cast
    rfl
  have hs : 2*(∑ d ∈ range q, (d : ℤ)) = (q : ℤ)*((q : ℤ)-1) := by
    by_cases h : q = 0
    · simp [h]
    have hm := sum_range_id_mul_two q
    have hm' : (((∑ d ∈ range q, d) * 2 : ℕ) : ℤ) = ((q*(q-1) : ℕ) : ℤ) := by rw [hm]
    have hpos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub hpos] at hm'
    linear_combination hm'
  have hqr : (n : ℤ) = (k : ℤ)*(q : ℤ)+r := by
    exact_mod_cast (Nat.div_add_mod n k).symm
  change 2*(k : ℤ)*(spanCount n k : ℤ) =
    (n : ℤ)^2 - k*(n : ℤ) + (r : ℤ)*(k-(r : ℤ))
  rw [he,sum_sub_distrib,← mul_sum,sum_add_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul, mul_one]
  linear_combination -(k : ℤ)^2*hs + ((n : ℤ) - (k : ℤ)*(q : ℤ) + (r : ℤ)-k)*(-hqr)

private theorem choose_four_scaled (m : ℕ) (hm : 3 ≤ m) :
    24*(m.choose 4 : ℤ) = (m : ℤ)*((m : ℤ)-1)*((m : ℤ)-2)*((m : ℤ)-3) := by
  have h : (m.descFactorial 4 : ℤ) = ((Nat.factorial 4 * m.choose 4 : ℕ) : ℤ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    Nat.cast_mul, mul_one] at h
  norm_num [Nat.factorial, Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub hm] at h
  linear_combination -h

/-- The quasi-polynomial is tied to the original placement count by
the exact incidence count, so its recurrence applies to that count. -/
theorem a296998_scaled (n : ℕ) : 24*(a296998 n : ℤ) = scaled n := by
  by_cases hn : n < 2
  · interval_cases n
    · have h := a296998_count 0
      norm_num [spanCount,Fin.sum_univ_succ,Nat.choose,scaled,scaledAt] at h ⊢
      exact_mod_cast h
    · have h := a296998_count 1
      norm_num [spanCount,Fin.sum_univ_succ,Nat.choose,scaled,scaledAt] at h ⊢
      exact_mod_cast h
  have hm : 3 ≤ n*n := le_trans (by decide : 3 ≤ 2*2) (Nat.mul_le_mul (by omega) (by omega))
  have hcount := congrArg (fun a : ℕ => (a : ℤ)) (a296998_count n)
  push_cast [Nat.cast_sub hm] at hcount
  have hchoose := choose_four_scaled (n*n) hm
  push_cast at hchoose
  have h2 : 4*(spanCount n 2 : ℤ) =
      (n : ℤ)^2 - 2*(n : ℤ) + ((n%2 : ℕ) : ℤ)*(2-((n%2 : ℕ) : ℤ)) :=
    spanCount_scaled n 2 (by decide)
  have h3 : 6*(spanCount n 3 : ℤ) =
      (n : ℤ)^2 - 3*(n : ℤ) + ((n%3 : ℕ) : ℤ)*(3-((n%3 : ℕ) : ℤ)) :=
    spanCount_scaled n 3 (by decide)
  have h4 : 8*(spanCount n 4 : ℤ) =
      (n : ℤ)^2 - 4*(n : ℤ) + ((n%4 : ℕ) : ℤ)*(4-((n%4 : ℕ) : ℤ)) :=
    spanCount_scaled n 4 (by decide)
  have r2 : ((n%2 : ℕ) : ℤ)*(2-((n%2 : ℕ) : ℤ)) = if n%2=1 then 1 else 0 := by
    have hb : n%2 < 2 := by omega
    interval_cases n%2 <;> norm_num
  have r3 : ((n%3 : ℕ) : ℤ)*(3-((n%3 : ℕ) : ℤ)) = if n%3=0 then 0 else 2 := by
    have hb : n%3 < 3 := by omega
    interval_cases n%3 <;> norm_num
  have r4 : ((n%4 : ℕ) : ℤ)*(4-((n%4 : ℕ) : ℤ)) =
      (if n%2=1 then 3 else 0) + (if n%4=2 then 4 else 0) := by
    rw [show n%2 = (n%4)%2 by omega]
    have hb : n%4 < 4 := by omega
    interval_cases n%4 <;> norm_num
  rw [r2] at h2
  rw [r3] at h3
  rw [r4] at h4
  unfold scaled scaledAt
  split_ifs at h2 h3 h4 ⊢ <;>
    linear_combination 24*hcount + hchoose - 12*(n : ℤ)*((n : ℤ)^2-3)*h2
      + 8*(n : ℤ)*h3 + 12*(n : ℤ)*h4

end ClosedForm


section Barker

/-- Ordinary generating series of the four-point counts, including grid size zero. -/
noncomputable def generatingSeries : ℤ⟦X⟧ := series (fun n => (a296998 n : ℤ))

/-- Barker's recurrence in signed arithmetic. The valid range also includes
n = 21 when the zero-size grid is included. -/
theorem recurrence_int (n : ℕ) (hn : 21 ≤ n) :
    (a296998 n : ℤ) = rhs (fun k => (a296998 k : ℤ)) n := by
  have h := scaled_rec n hn
  simp only [rhs, ← a296998_scaled] at h
  unfold rhs
  linarith

private theorem scaled_generating : denominator * series scaled = PowerSeries.C 24 * numerator := by
  ext n
  by_cases h : 21 ≤ n
  · rw [coeff_mul_denominator scaled n h,scaled_rec n h,sub_self,
      PowerSeries.coeff_C_mul,numerator_zero n h,mul_zero]
  · rw [denominator_expand]
    simp only [add_mul,sub_mul,one_mul,map_add,map_sub,coeff_smul_shift,series,
      PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,numerator,PowerSeries.coeff_X_pow]
    interval_cases n <;> norm_num [scaled,scaledAt]

/-- The rational generating function, written as an identity of formal power
series after multiplying by its denominator. -/
theorem generating_function : denominator * generatingSeries = numerator := by
  have h : series scaled = PowerSeries.C 24 * generatingSeries := by
    ext n
    simp only [PowerSeries.coeff_C_mul,generatingSeries,series,PowerSeries.coeff_mk]
    exact (a296998_scaled n).symm
  have e := scaled_generating
  rw [h, ← mul_assoc, mul_comm denominator (PowerSeries.C 24), mul_assoc] at e
  ext n
  have ee := congrArg (PowerSeries.coeff n) e
  simp only [PowerSeries.coeff_C_mul] at ee
  omega

theorem denominator_constant : PowerSeries.constantCoeff denominator = 1 := by
  simp [denominator]

/-- The quotient form in the formal power-series ring over the integers. -/
theorem generating_function_quotient :
    generatingSeries = PowerSeries.invOfUnit denominator 1 * numerator := by
  have h := PowerSeries.invOfUnit_mul denominator (1 : ℤˣ)
    (by simpa using denominator_constant)
  rw [← generating_function, ← mul_assoc, h, one_mul]

/-- The public statement's range, with all sequence values cast to integers. -/
theorem main_int :
    ∀ n : ℕ, 21 < n →
      (a296998 n : ℤ) =
        3 * (a296998 (n - 1) : ℤ) - (a296998 (n - 2) : ℤ) - 3 * (a296998 (n - 3) : ℤ)
        + (a296998 (n - 4) : ℤ) - 3 * (a296998 (n - 5) : ℤ) + 8 * (a296998 (n - 6) : ℤ)
        - 2 * (a296998 (n - 8) : ℤ) - 2 * (a296998 (n - 9) : ℤ) - 10 * (a296998 (n - 10) : ℤ)
        + 10 * (a296998 (n - 11) : ℤ) + 2 * (a296998 (n - 12) : ℤ) + 2 * (a296998 (n - 13) : ℤ)
        - 8 * (a296998 (n - 15) : ℤ) + 3 * (a296998 (n - 16) : ℤ) - (a296998 (n - 17) : ℤ)
        + 3 * (a296998 (n - 18) : ℤ) + (a296998 (n - 19) : ℤ) - 3 * (a296998 (n - 20) : ℤ)
        + (a296998 (n - 21) : ℤ) := by
  intro n hn
  exact recurrence_int n hn.le

end Barker

#print axioms a296998_count
#print axioms a296998_scaled
#print axioms recurrence_int
#print axioms generating_function
#print axioms generating_function_quotient
#print axioms main_int

end OMA.S_oeis_a296998

