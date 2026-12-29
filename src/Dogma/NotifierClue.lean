import Dogma.NotifierFacts




set_option autoImplicit false
namespace Dogma.NotifierClue

structure Detail where
  field : Key
  value : Key
  deriving DecidableEq, Repr

structure Clues where
  first : Detail
  second : Option Detail := none
  deriving DecidableEq, Repr

def Clues.items (c : Clues) := c.first :: c.second.toList



structure Datum where
  value : Key
  available : Moment
  confirmed : Option Moment



structure Inventory where
  people : List Person
  lookup : Person → Key → Option Datum
  through : Option Moment
  certified : Option Moment

inductive View where
  | facts
  | byDate (seen : Moment)
  deriving DecidableEq, Repr

def View.allows (v : View) (start : Moment) (stamp : Option Moment) : Bool :=
  match v with
  | .facts => true
  | .byDate seen => stamp.any fun t => t.inside start seen

def Documented (v : View) (start : Moment) (stamp : Option Moment) : Prop :=
  match v with
  | .facts => True
  | .byDate seen => ∃ k, stamp = some k ∧ start.through k = true ∧ k.through seen = true

theorem allows_iff (v start stamp) :
    View.allows v start stamp = true ↔ Documented v start stamp := by
  cases v <;> cases stamp <;> simp [View.allows, Documented, Option.any, Moment.inside]

def covered (v : View) (b : Inventory) (d : Moment) :=
  b.through.any fun h => d.through h && v.allows h b.certified

def Covered (v : View) (b : Inventory) (d : Moment) :=
  ∃ h, b.through = some h ∧ d.through h = true ∧ Documented v h b.certified

theorem covered_iff (v b d) : covered v b d = true ↔ Covered v b d := by
  cases e : b.through <;> simp [covered, Covered, e, Option.any, allows_iff]

def valueAt (v : View) (b : Inventory) (d : Moment) (p : Person) (k : Key) : Option Key := do
  let x ← b.lookup p k
  if x.available.through d && v.allows x.available x.confirmed then some x.value else none

def Visible (v : View) (b : Inventory) (d : Moment) (p : Person) (k y : Key) :=
  ∃ x, b.lookup p k = some x ∧ x.available.through d = true ∧
    Documented v x.available x.confirmed ∧ x.value = y

theorem value_iff (v b d p k y) : valueAt v b d p k = some y ↔ Visible v b d p k y := by
  cases e : b.lookup p k with
  | none => simp [valueAt, Visible, e]
  | some x =>
    simp [valueAt, Visible, e, allows_iff, and_assoc]



def fits (v b d) (c : Clues) (p : Person) :=
  c.items.all fun x => valueAt v b d p x.field == some x.value

def possible (v b d) (c : Clues) (p : Person) :=
  c.items.all fun x => (valueAt v b d p x.field).all fun y => y == x.value

def Matches (v b d) (c : Clues) (p : Person) :=
  ∀ x ∈ c.items, Visible v b d p x.field x.value

def Compatible (v b d) (c : Clues) (p : Person) :=
  ∀ x ∈ c.items, ∀ y, Visible v b d p x.field y → y = x.value

theorem fits_iff (v b d c p) : fits v b d c p = true ↔ Matches v b d c p := by
  simp [fits, List.all_eq_true, Matches, value_iff]

theorem possible_iff (v b d c p) : possible v b d c p = true ↔ Compatible v b d c p := by
  have step (x : Detail) :
      (valueAt v b d p x.field).all (fun y => y == x.value) = true ↔
        ∀ y, Visible v b d p x.field y → y = x.value := by
    simp only [← value_iff]
    cases valueAt v b d p x.field <;> simp [Option.all]
  simp only [possible, List.all_eq_true, step, Compatible]

theorem matches_possible {v b d c p} (h : Matches v b d c p) : Compatible v b d c p := by
  intro x m y hy
  exact Option.some.inj (((value_iff ..).mpr hy).symm.trans ((value_iff ..).mpr (h x m)))

def candidates (v : View) (b : Inventory) (d : Moment) (c : Clues) :=
  b.people.filter (possible v b d c)

theorem candidate_iff (v b d c q) :
    q ∈ candidates v b d c ↔ q ∈ b.people ∧ Compatible v b d c q := by
  simp [candidates, List.mem_filter, possible_iff]



def resolve (v : View) (b : Inventory) (d : Moment) (c : Clues) : Option Person :=
  match candidates v b d c with
  | [] => none
  | p :: ps => if covered v b d && fits v b d c p && ps.all (· == p) then some p else none

def Identifies (v : View) (b : Inventory) (d : Moment) (c : Clues) (p : Person) :=
  Covered v b d ∧ p ∈ b.people ∧ Matches v b d c p ∧
  ∀ q ∈ b.people, Compatible v b d c q → q = p

theorem resolve_iff (v b d c p) :
    resolve v b d c = some p ↔ Identifies v b d c p := by
  have spec : Identifies v b d c p ↔
      Covered v b d ∧ Matches v b d c p ∧ p ∈ candidates v b d c ∧
      ∀ q ∈ candidates v b d c, q = p := by
    simp only [Identifies, candidate_iff]
    constructor
    · rintro ⟨h,m,f,u⟩
      exact ⟨h,f,⟨m,matches_possible f⟩,fun q e => u q e.1 e.2⟩
    · rintro ⟨h,f,⟨m,_⟩,u⟩
      exact ⟨h,m,f,fun q n w => u q ⟨n,w⟩⟩
  rw [spec, resolve]
  cases candidates v b d c with
  | nil => simp
  | cons q qs =>
    dsimp only
    have guard : (covered v b d && fits v b d c q && qs.all (· == q)) = true ↔
        (Covered v b d ∧ Matches v b d c q) ∧ ∀ x ∈ qs, x = q := by
      simp [covered_iff, fits_iff, List.all_eq_true]
    constructor
    · split
      · rename_i h
        replace h := guard.mp h
        intro eq
        have := Option.some.inj eq
        subst p
        exact ⟨h.1.1,h.1.2,by simp,fun y m => (List.mem_cons.mp m).elim id (h.2 y)⟩
      · simp
    · rintro ⟨h,f,_,u⟩
      have e := u q (by simp)
      subst q
      exact if_pos (guard.mpr ⟨⟨h,f⟩,fun y m => u y (List.mem_cons_of_mem _ m)⟩)



def Extends (v w : View) :=
  ∀ start stamp, Documented v start stamp → Documented w start stamp

theorem later {u t : Moment} (h : u.through t = true) : Extends (.byDate u) (.byDate t) := by
  rintro start stamp ⟨k,m,x,y⟩
  refine ⟨k,m,x,?_⟩
  simp only [Moment.through_iff] at h y ⊢
  omega

theorem to_facts (v : View) : Extends v .facts := fun _ _ _ => True.intro

theorem persists {v w b d c p} (e : Extends v w)
    (h : Identifies v b d c p) : Identifies w b d c p := by
  have keep {q k y} : Visible v b d q k y → Visible w b d q k y := by
    rintro ⟨x,m,s,z,r⟩
    exact ⟨x,m,s,e _ _ z,r⟩
  obtain ⟨⟨a,ha,t,g⟩,m,f,u⟩ := h
  exact ⟨⟨a,ha,t,e _ _ g⟩,m,fun x hx => keep (f x hx),
    fun q hq fitsQ => u q hq (fun x k y z => fitsQ x k y (keep z))⟩

theorem horizon {v b d c p} (h : resolve v b d c = some p) :
    ∃ last, b.through = some last ∧ d.through last = true ∧ Documented v last b.certified :=
  ((resolve_iff ..).mp h).1



theorem external_iff (v b d c p) (R : Person → Prop)
    (bound : ∀ q, Compatible v b d c q → (R q ↔ q ∈ b.people)) :
    resolve v b d c = some p ↔
      Covered v b d ∧ R p ∧ Matches v b d c p ∧ ∀ q, R q → Compatible v b d c q → q = p := by
  rw [resolve_iff]
  constructor
  · rintro ⟨h,m,f,u⟩
    exact ⟨h,(bound _ (matches_possible f)).mpr m,f,fun q r k => u q ((bound q k).mp r) k⟩
  · rintro ⟨h,m,f,u⟩
    exact ⟨h,(bound _ (matches_possible f)).mp m,f,fun q r k => u q ((bound q k).mpr r) k⟩



def Inventory.add (b : Inventory) (q : Person) := {b with people := q :: b.people}

theorem irrelevant (v b d c q) (h : ¬ Compatible v b d c q) :
    resolve v (b.add q) d c = resolve v b d c := by
  have eq : candidates v (b.add q) d c = candidates v b d c := by
    have no : possible v b d c q = false := by
      cases e : possible v b d c q
      · rfl
      · exact False.elim (h ((possible_iff ..).mp e))
    change (q :: b.people).filter (possible v b d c) = b.people.filter (possible v b d c)
    simp [no]
  unfold resolve
  rw [eq]
  rfl




theorem same_view {v w b a d c}
    (cover : Covered v b d ↔ Covered w a d)
    (people : ∀ p, p ∈ b.people ↔ p ∈ a.people)
    (values : ∀ p ∈ b.people, ∀ x ∈ Clues.items c,
      valueAt v b d p x.field = valueAt w a d p x.field) :
    resolve v b d c = resolve w a d c := by
  have visible (p) (hp : p ∈ b.people) (x) (hx : x ∈ c.items) (y) :
      Visible v b d p x.field y ↔ Visible w a d p x.field y := by
    rw [← value_iff, ← value_iff, values p hp x hx]
  have iff (p) : resolve v b d c = some p ↔ resolve w a d c = some p := by
    rw [resolve_iff, resolve_iff]
    constructor
    · rintro ⟨h,m,f,u⟩
      exact ⟨cover.mp h,(people p).mp m,fun x k => (visible p m x k _).mp (f x k),
        fun q n a' => u q ((people q).mpr n)
          (fun x k y z => a' x k y ((visible q ((people q).mpr n) x k y).mp z))⟩
    · rintro ⟨h,m,f,u⟩
      have n := (people p).mpr m
      exact ⟨cover.mpr h,n,fun x k => (visible p n x k _).mpr (f x k),
        fun q k a' => u q ((people q).mp k)
          (fun x j y z => a' x j y ((visible q k x j y).mpr z))⟩
  cases e : resolve w a d c with
  | some p => exact (iff p).mpr e
  | none =>
    cases k : resolve v b d c with
    | none => rfl
    | some p => exact ((iff p).mp k).symm.trans e

theorem duplicate (v b d c q) (h : q ∈ b.people) :
    resolve v (b.add q) d c = resolve v b d c := by
  refine same_view (b := b.add q) (a := b) (v := v) (w := v) (d := d) (c := c) Iff.rfl ?_ (fun _ _ _ _ => rfl)
  intro x
  change x ∈ q :: b.people ↔ x ∈ b.people
  rw [List.mem_cons]
  exact ⟨fun e => e.elim (fun k => k.symm ▸ h) id, Or.inr⟩

theorem twin {v b d c x y} (hx : x ∈ b.people) (hy : y ∈ b.people)
    (ex : Compatible v b d c x) (ey : Compatible v b d c y) (ne : x ≠ y) :
    resolve v b d c = none := by
  cases h : resolve v b d c with
  | none => rfl
  | some p =>
    have only := ((resolve_iff ..).mp h).2.2.2
    exact False.elim (ne ((only x hx ex).trans (only y hy ey).symm))

end Dogma.NotifierClue
