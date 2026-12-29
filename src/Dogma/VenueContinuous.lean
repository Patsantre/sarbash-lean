import Dogma.VenueHistoryTrace



set_option autoImplicit false
namespace Dogma.Venue.History.Continuous

inductive Source where
  | samples
  | allChanges
  deriving DecidableEq, Repr

def recent (t : Moment) (e : Entry) : List Entry → Entry
  | [] => e
  | x::xs => if x.time.through t then recent t x xs else e

theorem choose (t : Moment) (e : Entry) (xs : List Entry)
    (ok : Trace.Admissible (e::xs)) (prior : e.time.through t = true) :
    recent t e xs ∈ e::xs ∧ (recent t e xs).time.through t = true ∧
      ∀ y ∈ e::xs, y.time.through t = true → y.time.through (recent t e xs).time = true := by
  induction xs generalizing e with
  | nil =>
    simp [recent,prior,Moment.through_iff]
  | cons x xs ih =>
    cases ok with
    | cons _ _ good sep =>
      rw [recent]
      split
      · rename_i m
        obtain ⟨k,h,last⟩ := ih x good m
        refine ⟨.tail _ k,h,?_⟩
        intro y u l
        rcases List.mem_cons.mp u with rfl|w
        · have r := (sep _ k).2
          rw [Moment.through_iff]
          omega
        exact last _ w l
      · rename_i m
        refine ⟨.head _,prior,?_⟩
        intro y u l
        rcases List.mem_cons.mp u with rfl|w
        · simp [Moment.through]
        rw [Moment.through_iff] at m l
        rcases List.mem_cons.mp w with rfl|a
        · contradiction
        cases good with
        | cons _ _ _ after =>
          have h := (after y a).2
          omega

theorem exactEntry (e y : Entry) (xs : List Entry)
    (ok : Trace.Admissible (e::xs)) (p : y ∈ e::xs) :
    recent y.time e xs = y := by
  induction xs generalizing e with
  | nil => simp at p; exact p.symm
  | cons x xs ih =>
    cases ok with
    | cons _ _ good sep =>
      rw [recent]
      rcases List.mem_cons.mp p with rfl|w
      · have h := (sep x (.head _)).2
        exact if_neg (by rw [Moment.through_iff]; omega)
      have prev : x.time.through y.time = true := by
        rcases List.mem_cons.mp w with rfl|a
        · simp [Moment.through]
        cases good with
        | cons _ _ _ after =>
          have h := (after y a).2
          rw [Moment.through_iff]
          omega
      exact (if_pos prev).trans (ih x good w)

def inside (s : Span) (t : Moment) := s.first.time.through t && t.through s.performed

def lookupAt (s : Span) (t : Moment) : Source → Option Entry
  | .samples => lookup s t
  | .allChanges =>
    if valid s && inside s t then some (recent t s.first s.later) else none

def site (s : Span) (r : Reading) (t : Moment) (v : Source) :=
  (lookupAt s t v).bind (address s r)

theorem lastChange {s : Span} {t} (h : Valid s) (a : inside s t = true) :
    ∃ e ∈ s.entries, lookupAt s t .allChanges = some e ∧
      e.time.through t = true ∧
      ∀ y ∈ s.entries, y.time.through t = true → y.time.through e.time = true := by
  obtain ⟨k,d,g⟩ := choose t s.first s.later h.1 ((Bool.and_eq_true ..).mp a).1
  exact ⟨_,k,by simp [lookupAt,valid_iff,h,a],d,g⟩

theorem onRecord {s : Span} (h : Valid s) (e : Entry) (m : e ∈ s.entries) (v : Source) :
    lookupAt s e.time v = some e := by
  cases v with
  | samples => exact (lookup_iff ..).mpr ⟨h,m,rfl⟩
  | allChanges =>
    have l : s.first.time.through e.time = true := by
      rcases List.mem_cons.mp m with rfl|p
      · simp [Moment.through]
      have u := (interval s h e p).1
      rw [Moment.before_iff] at u
      rw [Moment.through_iff]
      omega
    simp [lookupAt,valid_iff,h,inside,l,(h.2.2 _ m).2.1,exactEntry _ _ _ h.1 m]

def Throughout (s : Span) (r : Reading) (a : Nat) :=
  Valid s ∧ ∀ t, inside s t = true → site s r t .allChanges = some a

theorem continuous (s r a) : examine s r = .preserved a ↔ Throughout s r a := by
  rw [preserved_iff]
  constructor
  · rintro ⟨h,p,k⟩
    refine ⟨h,?_⟩
    intro t i
    obtain ⟨e,m,l,_⟩ := lastChange h i
    rw [site,l]
    apply (address_iff ..).mpr
    rcases List.mem_cons.mp m with rfl|w
    · exact p
    exact k e w
  · rintro ⟨h,g⟩
    have z (e : Entry) (m : e ∈ s.entries) : AtSite s r e a := by
      have l : inside s e.time = true := by
        have bound := onRecord h e m .allChanges
        simp only [lookupAt] at bound
        split at bound
        · rename_i k
          exact ((Bool.and_eq_true ..).mp k).2
        contradiction
      have hit := g _ l
      rw [site,onRecord h e m] at hit
      exact (address_iff ..).mp hit
    exact ⟨h,z _ (.head _),fun e p => z e (.tail _ p)⟩



def assess (s : Span) (r : Reading) (v : Source) : Outcome :=
  match examine s r, v with
  | .preserved _, .samples => .unresolved
  | w, _ => w

theorem stable (s r v a) :
    assess s r v = .preserved a ↔ v = .allChanges ∧ Throughout s r a := by
  rw [← continuous]
  cases v <;> cases h : examine s r <;> simp [assess,h]

theorem changed (s r v a) :
    assess s r v = .changed a ↔ Valid s ∧ AtSite s r s.first a ∧ Break s r a := by
  rw [← changed_iff]
  cases v <;> cases h : examine s r <;> simp [assess,h]

end Dogma.Venue.History.Continuous
