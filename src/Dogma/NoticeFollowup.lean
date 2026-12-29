import Dogma.NoticePortions





set_option autoImplicit false
namespace Dogma.Repeat.NoticeService.Parts
open NoticeThing (Transfer Letter Mail Report)
open Accepted.Completion (Scope)

def afterStart (d : Duty) (l : Letter) := d.since.earlier l.message.sent.time

def later (d : Duty) (s : Mail) : Mail :=
  {s with letters := s.letters.filter (afterStart d)}

theorem later_iff (d s l) :
    l ∈ (later d s).letters ↔ l ∈ s.letters ∧ d.since.earlier l.message.sent.time = true := by
  simp [later,afterStart,List.mem_filter]



def linked (d : Duty) (s : Mail) (l : Letter) :=
  match d.about with
  | .cash .. => false
  | .goods b a p _ =>
    let m := l.message
    l.about == d.about.reference && m.payment == a.uid && m.debt == b.key &&
    m.sender == b.debtor && m.recipient == p && Immediate.visible s.asOf m &&
    (Immediate.arrival s.asOf m).all (fun (z : Immediate.Stamp) => m.sent.time.earlier z.time) &&
    (!l.undated.isSome || (m.got.isNone && m.sent.time.earlier s.asOf))

def register (d : Duty) (s : Mail) :=
  Immediate.apart (s.letters.map Letter.message) &&
  s.letters.all fun l => afterStart d l || linked d s l

def Full (d : Duty) (s : Mail) :=
  Immediate.apart (s.letters.map Letter.message) = true ∧
  ∀ l ∈ s.letters, d.since.earlier l.message.sent.time = true ∨ linked d s l = true

theorem register_iff (d s) : register d s = true ↔ Full d s := by
  simp [register,Full,List.all_eq_true,afterStart]

def follow (o : Option Duty) (s : Mail) : Option Report :=
  match o with
  | none => none
  | some d => if register d s then review (some d) (later d s) else none

theorem follow_iff (d s r) :
    follow (some d) s = some r ↔ Full d s ∧ Checked d (later d s) ∧
      r = NoticeThing.report d.about (later d s) := by
  by_cases h : Full d s <;> simp [follow,register_iff,h,review_iff]

private theorem unchanged (d : Duty) (ls : List Letter)
    (h : ∀ l ∈ ls, afterStart d l = true) :
    ls.filter (afterStart d) = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have a := h l (by simp)
    have b := ih fun j m => h j (by simp [m])
    simp [List.filter,a,b]

theorem same (d s) (h : ∀ l ∈ s.letters, afterStart d l = true) :
    follow (some d) s = review (some d) s := by
  have z : later d s = s := by simp [later,unchanged d _ h]
  simp only [follow,z]
  split
  · rfl
  next w =>
    cases e : review (some d) s with
    | none => rfl
    | some r =>
      obtain ⟨_,eq,ok,_⟩ := (review_iff ..).mp e
      cases eq
      have v := (NoticeThing.valid_iff ..).mpr ok.1
      have a : Immediate.apart (s.letters.map Letter.message) = true := by
        simp only [NoticeThing.valid,Bool.and_eq_true] at v
        exact v.1.2
      exact absurd ((register_iff ..).mpr ⟨a,fun l m => .inl (h l m)⟩) w

def result (x : Transfer) (e : Stage) (s : Mail) : Row :=
  let o := arise x .ordinary e
  ⟨some e,status x .ordinary,o,attempts s,follow o s⟩

def inspect (v : Scope) (x : Transfer) (ps : List Part) (s : Mail) :=
  (outcomes v x ps s.asOf).map fun e => result x e s

theorem possible_iff (v x ps s d) :
    (∃ y ∈ inspect v x ps s, y.duty = some d) ↔ Ground v x ps s.asOf d := by
  constructor
  · rintro ⟨y,m,w⟩
    obtain ⟨e,a,rfl⟩ := List.mem_map.mp m
    exact ((duty_iff ..).mp ⟨a,w⟩).1
  intro h
  obtain ⟨a,w⟩ := (duty_iff v x ps s.asOf _ d).mpr ⟨h,rfl⟩
  exact ⟨_,List.mem_map.mpr ⟨_,a,rfl⟩,w⟩

theorem mail_iff (v x ps s d r) :
    (∃ y ∈ inspect v x ps s, y.duty = some d ∧ y.mail = some r) ↔
    Ground v x ps s.asOf d ∧ Full d s ∧ Checked d (later d s) ∧
    r = NoticeThing.report d.about (later d s) := by
  constructor
  · rintro ⟨y,m,w,k⟩
    refine ⟨(possible_iff ..).mp ⟨y,m,w⟩,(follow_iff ..).mp ?_⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
    rw [← w]
    exact k
  rintro ⟨g,ok⟩
  obtain ⟨y,m,w⟩ := (possible_iff ..).mpr g
  refine ⟨y,m,w,?_⟩
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
  change follow (result x e s).duty s = some r
  rw [w]
  exact (follow_iff ..).mpr ok

theorem preserved {v x ps s y} (m : y ∈ inspect v x ps s) (l q) :
    (l,q) ∈ y.observed ↔ l ∈ s.letters ∧ l.message.sent.time.through s.asOf = true ∧
      q = NoticeThing.receipt s l := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
  exact attempts_iff ..

end Dogma.Repeat.NoticeService.Parts
