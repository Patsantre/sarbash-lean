import Dogma.ProductionAccess




set_option autoImplicit false
namespace Dogma.Injury.Production.FactoryRange
open Plan

def ends (xs : List Pact) (ys : List Asset) : List Moment :=
  ys.map Asset.untilTime ++ xs.map Pact.expires


def Pending (xs : List Pact) (ys : List Asset) (z : Slot) (ds : List Moment) :=
  ∀ t ∈ ends xs ys, z.start.earlier t = true → t.earlier z.stop = true → t ∈ ds



theorem extend (s xs ys z) (p : Pending xs ys z [])
    (valid : z.start.earlier z.stop = true) (seen : z.stop.through s = true)
    (h : capable (unit z z.start) s xs ys = true) : capable z s xs ys = true := by
  have reach (t) (mem : t ∈ ends xs ys) (after : (tick z.start).through t = true) :
      z.stop.through t = true := by
    have later : z.start.earlier t = true := by
      simp only [tick,Moment.through_iff,Moment.before_iff] at after ⊢
      omega
    have no : t.earlier z.stop ≠ true := fun v => List.not_mem_nil t (p t mem later v)
    simp only [Ne, Moment.before_iff] at no
    rw [Moment.through_iff]
    omega
  obtain ⟨a,m,_,_,l,b,o,e,r,j,g⟩ := (source ..).mp h
  apply (source ..).mpr
  refine ⟨a,m,valid,seen,l,reach _ (Joint.append.mpr (.inl
    (List.mem_map_of_mem Asset.untilTime m))) b,o,e,r,j,?_⟩
  rcases g with own | ⟨q,k,i,u,w,x,y,v,f,c⟩
  · exact .inl own
  · exact .inr ⟨q,k,i,u,w,x,reach _ (Joint.append.mpr (.inr
      (List.mem_map_of_mem Pact.expires k))) y,v,f,c⟩


theorem adjacent (s xs ys) (z : Slot) (d : Moment) (ls rs : List Moment) :
    Covers s xs ys z (ls ++ d :: rs) ↔
      Covers s xs ys {z with stop := d} ls ∧ Covers s xs ys {z with start := d} rs := by
  simp only [← covered]
  induction ls generalizing z with
  | nil => simp only [List.nil_append,run,Bool.and_eq_true]
  | cons a ls ih =>
    rw [show (a :: ls) ++ d :: rs = a :: (ls ++ d :: rs) from rfl,run,run]
    simp only [Bool.and_eq_true,ih,and_assoc]

inductive Search where
  | ready (cuts : List Moment)
  | shortage (atTime : Moment)
  deriving DecidableEq, Repr



def scan (s : Moment) (xs : List Pact) (ys : List Asset) : List Moment → Slot → Search
  | [], z => if capable z s xs ys then .ready [] else .shortage z.start
  | d :: ds, z =>
    if z.start.earlier d && d.earlier z.stop then
      match scan s xs ys ds {z with stop := d} with
      | .shortage t => .shortage t
      | .ready ls =>
        match scan s xs ys ds {z with start := d} with
        | .shortage t => .shortage t
        | .ready rs => .ready (ls ++ d :: rs)
    else scan s xs ys ds z

def solve (s xs ys z) := scan s xs ys (ends xs ys) z


def Correct (s : Moment) (xs : List Pact) (ys : List Asset) (z : Slot) : Search → Prop
  | .ready ms => Covers s xs ys z ms
  | .shortage d => gap s xs ys z d = true ∧
      ∀ t, during z t = true → t.earlier d = true → capable (unit z t) s xs ys = true

private theorem splitLeft (xs ys z d ds) (p : Pending xs ys z (d :: ds))
    (b : d.earlier z.stop = true) : Pending xs ys {z with stop := d} ds := by
  intro t m l r
  rcases List.mem_cons.mp (p t m l (Moment.trans r b)) with eq | mem
  · change t.earlier d = true at r
    simp [eq,Moment.before_iff] at r
  · exact mem

private theorem splitRight (xs ys z d ds) (p : Pending xs ys z (d :: ds))
    (a : z.start.earlier d = true) : Pending xs ys {z with start := d} ds := by
  intro t m l r
  rcases List.mem_cons.mp (p t m (Moment.trans a l) r) with eq | mem
  · change d.earlier t = true at l
    simp [eq,Moment.before_iff] at l
  · exact mem

theorem scan_correct (s xs ys ds z) (p : Pending xs ys z ds)
    (valid : z.start.earlier z.stop = true) (seen : z.stop.through s = true) :
    Correct s xs ys z (scan s xs ys ds z) := by
  induction ds generalizing z with
  | nil =>
    rw [scan]
    split
    · rename_i h
      exact (covered ..).mp h
    · rename_i h
      have no : capable (unit z z.start) s xs ys = false := by
        simpa using (show ¬ capable (unit z z.start) s xs ys = true from
          fun g => h (extend s xs ys z p valid seen g))
      refine ⟨by simp [gap,during,valid,seen,no,Moment.through_iff],?_⟩
      intro t inside lt
      simp only [during,Bool.and_eq_true,Moment.through_iff,Moment.before_iff] at inside lt
      omega
  | cons d ds ih =>
    rw [scan]
    split
    · rename_i cut
      obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp cut
      have before : d.through s = true := by
        rw [Moment.before_iff] at b
        rw [Moment.through_iff] at seen ⊢
        omega
      have left := ih _ (splitLeft _ _ _ _ _ p b) a before
      cases hl : scan s xs ys ds {z with stop := d} with
      | shortage u =>
        rw [hl,Correct] at left
        obtain ⟨g,earlier⟩ := left
        simp only [gap,during,Bool.and_eq_true] at g
        refine ⟨?_,?_⟩
        · simp only [gap,during,Bool.and_eq_true]
          exact ⟨⟨⟨g.1.1.1,Moment.trans g.1.1.2 b⟩,seen⟩,g.2⟩
        · intro t ht tu
          exact earlier t ((Bool.and_eq_true ..).mpr
            ⟨((Bool.and_eq_true ..).mp ht).1,Moment.trans tu g.1.1.2⟩) tu
      | ready ls =>
        rw [hl,Correct] at left
        have right := ih _ (splitRight _ _ _ _ _ p a) b seen
        simp only
        cases hr : scan s xs ys ds {z with start := d} with
        | ready rs =>
          rw [hr,Correct] at right
          exact (adjacent ..).mpr ⟨left,right⟩
        | shortage u =>
          rw [hr,Correct] at right
          obtain ⟨g,earlier⟩ := right
          simp only [gap,during,Bool.and_eq_true] at g
          refine ⟨?_,?_⟩
          · have first : z.start.through u = true := by
              have du : d.through u = true := g.1.1.1
              rw [Moment.before_iff] at a
              rw [Moment.through_iff] at du ⊢
              omega
            simp only [gap,during,Bool.and_eq_true]
            exact ⟨⟨⟨first,g.1.1.2⟩,seen⟩,g.2⟩
          · intro t ht tu
            obtain ⟨l,r⟩ := (Bool.and_eq_true ..).mp ht
            by_cases k : t.earlier d = true
            · exact continuity s xs ys {z with stop := d} ls t ((covered ..).mpr left)
                ((Bool.and_eq_true ..).mpr ⟨l,k⟩)
            · have dt : d.through t = true := by
                rw [Moment.before_iff] at k
                rw [Moment.through_iff]
                omega
              exact earlier t ((Bool.and_eq_true ..).mpr ⟨dt,r⟩) tu
    · rename_i skip
      apply ih _ _ valid seen
      intro t m l r
      rcases List.mem_cons.mp (p t m l r) with eq | mem
      · subst t
        exact False.elim (skip ((Bool.and_eq_true ..).mpr ⟨l,r⟩))
      · exact mem

theorem solved (s xs ys) (z : Slot)
    (valid : z.start.earlier z.stop = true) (seen : z.stop.through s = true) :
    Correct s xs ys z (solve s xs ys z) :=
  scan_correct _ _ _ _ _ (fun _ mem _ _ => mem) valid seen



theorem impossible (s xs ys) (z : Slot)
    (valid : z.start.earlier z.stop = true) (seen : z.stop.through s = true) :
    (∃ d, solve s xs ys z = .shortage d) ↔ ∀ ms, ¬ Covers s xs ys z ms := by
  have ok := solved s xs ys z valid seen
  constructor
  · rintro ⟨d,e⟩
    rw [e,Correct] at ok
    exact excludes _ _ _ _ _ ok.1
  · intro no
    cases h : solve s xs ys z with
    | ready ms =>
      rw [h,Correct] at ok
      exact False.elim (no ms ok)
    | shortage d => exact ⟨d,rfl⟩

theorem possible (s xs ys) (z : Slot)
    (valid : z.start.earlier z.stop = true) (seen : z.stop.through s = true) :
    (∃ ms, solve s xs ys z = .ready ms) ↔ ∃ ms, Covers s xs ys z ms := by
  constructor
  · rintro ⟨ms,e⟩
    have ok := solved s xs ys z valid seen
    rw [e,Correct] at ok
    exact ⟨ms,ok⟩
  · rintro ⟨ms,g⟩
    cases h : solve s xs ys z with
    | ready cs => exact ⟨cs,rfl⟩
    | shortage d =>
      exact False.elim (((impossible s xs ys z valid seen).mp ⟨d,h⟩) ms g)

def FirstGap (s : Moment) (xs : List Pact) (ys : List Asset) (z : Slot) (d : Moment) : Prop :=
  gap s xs ys z d = true ∧ ∀ t, gap s xs ys z t = true → d.through t = true

theorem earliest (s xs ys) (z : Slot) (d : Moment)
    (valid : z.start.earlier z.stop = true) (seen : z.stop.through s = true) :
    solve s xs ys z = .shortage d ↔ FirstGap s xs ys z d := by
  have first (u : Moment) (e : solve s xs ys z = .shortage u) : FirstGap s xs ys z u := by
    have ok := solved s xs ys z valid seen
    rw [e,Correct] at ok
    refine ⟨ok.1,?_⟩
    intro t h
    have no : ¬ t.earlier u = true := by
      intro tu
      simp only [gap,Bool.and_eq_true] at h
      have yes := ok.2 t h.1.1 tu
      simp [yes] at h
    rw [Moment.before_iff] at no
    rw [Moment.through_iff]
    omega
  refine ⟨first d,?_⟩
  intro h
  obtain ⟨u,e⟩ := (impossible _ _ _ _ valid seen).mpr (excludes _ _ _ _ _ h.1)
  have k := first u e
  have ud := k.2 d h.1
  have du := h.2 u k.1
  have eq : u = d := by
    cases u
    cases d
    simp only [Moment.through_iff,Moment.mk.injEq] at ud du ⊢
    omega
  exact eq ▸ e

theorem gap_iff (s xs ys) (z : Slot)
    (valid : z.start.earlier z.stop = true) (seen : z.stop.through s = true) :
    (∃ d, gap s xs ys z d = true) ↔ ∀ ms, ¬ Covers s xs ys z ms := by
  constructor
  · rintro ⟨d,g⟩
    exact excludes _ _ _ _ d g
  · intro no
    obtain ⟨d,e⟩ := (impossible _ _ _ _ valid seen).mpr no
    have ok := solved s xs ys z valid seen
    rw [e,Correct] at ok
    exact ⟨d,ok.1⟩
end Dogma.Injury.Production.FactoryRange
