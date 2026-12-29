import Dogma.PactConcern

set_option autoImplicit false
namespace Dogma.Cession.Votes.PactConcern
open PactQuorum






def Whole (d : Dossier) (t : Moment) :=
  (d.x.move.date.through t = true ∧ Matches d.x.right d.x.move ∧
    0 < d.x.right.b.units ∧ d.x.right.char = .ordinary) ∧
  PartnerPact.Full d.x.right d.x.move (bargain d.x d.marks)

def whole (d : Dossier) (t : Moment) :=
  inspect d.x.right d.x.move t == .pass &&
    decide (d.x.right.b.conduct = .doAct ∧ d.x.right.b.units = d.x.amount ∧
      d.x.move.next ≠ d.x.move.debtor)

theorem whole_iff (d t) : whole d t = true ↔ Whole d t := by
  simp only [whole,Bool.and_eq_true,beq_iff_eq,Cession.pass_iff,decide_eq_true_eq]
  rfl

def replacement (s : Story) (t : Moment) : Option Bool :=
  if whole s.d t then
    match assess s t with
    | some true => (acquire s t).map fun _ => true
    | some false => some false
    | none => none
  else none

def Changed (s : Story) (t : Moment) :=
  Whole s.d t ∧ Possible s t ∧ Confirmed s t

def Kept (s : Story) (t : Moment) :=
  Whole s.d t ∧ Usable s ∧ ¬ Terms s.d t

theorem changed_iff (s t) : replacement s t = some true ↔ Changed s t := by
  have existsShare : (∃ z, acquire s t = some z) ↔ Possible s t ∧ Confirmed s t := by
    simp only [acquire_iff,← split_iff]
    exact ⟨fun ⟨_,a,b,_⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨_,a,b,rfl⟩⟩
  rw [replacement,Changed,← whole_iff,← existsShare]
  split
  · next w =>
    cases a : assess s t with
    | none => simp [w,existsShare,← possible_iff,a]
    | some b =>
      cases b
      · simp [w,existsShare,← possible_iff,a]
      · simp [w,Option.map_eq_some']
  · next w => simp [w]

theorem kept_iff (s t) : replacement s t = some false ↔ Kept s t := by
  rw [replacement,Kept,← whole_iff,← denied_iff]
  cases whole s.d t <;> cases assess s t with
  | none => simp
  | some b => cases b <;> simp [Option.map_eq_some']

def side (d : Dossier) (b : Bool) : Parties.Side :=
  if b then Outsider.replace d.x.move d.xs else ⟨d.x.move.old,others d.x.move d.xs⟩

def roster (s : Story) (t : Moment) := (replacement s t).map (side s.d)

theorem roster_iff (s t xs) : roster s t = some xs ↔
    (Changed s t ∧ xs = side s.d true) ∨ (Kept s t ∧ xs = side s.d false) := by
  rw [roster,Option.map_eq_some',← changed_iff,← kept_iff]
  constructor
  · rintro ⟨_|_,h,rfl⟩
    · exact .inr ⟨h,rfl⟩
    · exact .inl ⟨h,rfl⟩
  · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩)
    · exact ⟨true,h,rfl⟩
    · exact ⟨false,h,rfl⟩

theorem people {s t xs} (h : roster s t = some xs) :
    (s.d.x.move.next ∈ xs.ids ↔ Changed s t) ∧
    (s.d.x.move.old ∈ xs.ids ↔ Kept s t) ∧
    ∀ p, p ≠ s.d.x.move.next → p ≠ s.d.x.move.old → (p ∈ xs.ids ↔ p ∈ s.d.xs) := by
  rcases (roster_iff ..).mp h with ⟨m,rfl⟩ | ⟨k,rfl⟩
  · have no : ¬ Kept s t := by
      intro k
      exact k.2.2 m.2.1.2
    have diff := m.2.1.1.1.2.2.2
    simp [side,Outsider.participants,m,no,diff]
    intro p a b
    simp [a,b]
  · have no : ¬ Changed s t := fun m => k.2.2 m.2.1.2
    have diff := Ne.symm k.2.1.1.2.2.2
    simp [side,Parties.Side.ids,others,List.mem_filter,k,no,diff,k.2.1.2.1]
    intro p _ b
    simp [b]






structure Cooperation where
  right : Right
  person : Person
  skilled : List Person

def lost (s : Story) (t : Moment) (c : Cooperation) : Option Bool := do
  guard (decide (c.right = s.d.x.right ∧ c.person ∈ s.d.xs ∧ c.person ≠ s.d.x.move.old))
  let current ← roster s t
  return decide (s.d.x.move.old ∈ c.skilled ∧ current.one ∉ c.skilled)



theorem lost_iff (s t c) : lost s t c = some true ↔
    c.right = s.d.x.right ∧ c.person ∈ s.d.xs ∧ c.person ≠ s.d.x.move.old ∧
    Changed s t ∧ s.d.x.move.old ∈ c.skilled ∧ s.d.x.move.next ∉ c.skilled := by
  unfold lost
  simp only [guard,decide_eq_true_eq]
  split
  · next h =>
    rw [← changed_iff,roster]
    cases replacement s t with
    | none => simp
    | some b => cases b <;> simp [side,Outsider.replace,h.1,h.2.1,h.2.2]
  · next h =>
    exact iff_of_false (by simp) (fun x => h ⟨x.1,x.2.1,x.2.2.1⟩)





structure Covenant where
  right : Right
  creditors : List Person
  deriving DecidableEq

def Linked (d : Dossier) (j : Option Covenant) :=
  j = some ⟨d.x.right,d.xs⟩ ∧ d.x.move.debtor ∉ d.xs

def linked (d : Dossier) (j : Option Covenant) :=
  j == some (Covenant.mk d.x.right d.xs) && decide (d.x.move.debtor ∉ d.xs)

theorem linked_iff (d j) : linked d j = true ↔ Linked d j := by
  simp [linked,Linked]



theorem joint_projection {s t j} (c : Changed s t) (a : Linked s.d j) :
    Moved s.d none t := by
  obtain ⟨⟨_,full⟩,⟨⟨⟨dist,old,many,_⟩,out,_⟩,bg,both,rest⟩,_⟩ := c
  refine ⟨full,⟨⟨dist,old,out,many,a.2⟩,?_⟩,(rest_iff ..).mpr ⟨bg,both⟩,?_⟩
  · simp
  · exact .inr ⟨by simp,rest⟩

open Plural.Active




def transfers (d : Dossier) (b : Bool) (q : Tape) : Tape :=
  if b then q else
    {q with handovers := q.handovers.filter (fun w => w.what.recipient != d.x.move.next)}

def account (d : Dossier) (b : Bool) : FileAt := Outsider.file d.x.right (side d b)

def observe (s : Story) (j : Option Covenant) (t : Moment) (q : Tape) (p : Person) := do
  guard (linked s.d j && Outsider.clearTape s.d.x.move q t)
  let b ← replacement s t
  Balance.check .fixed .all (account s.d b) (transfers s.d b q) t p

def Record (s : Story) (t : Moment) (q : Tape) (p : Person) (b : Bool) (y : Balance.Answer) :=
  let f := account s.d b
  let a := transfers s.d b q
  let e := Plural.Active.scope f a t
  p ∈ (side s.d b).ids ∧ ∃ z, Plural.Active.Coherent f e ∧
    Plural.Active.Moves .fixed .all f e.demands (Plural.Active.start f) e.handovers z ∧
    Balance.response f .all a t p z.due = y

theorem observe_iff (s j t q p y) : observe s j t q p = some y ↔
    Linked s.d j ∧ Outsider.clearTape s.d.x.move q t = true ∧
      ((Changed s t ∧ Record s t q p true y) ∨ (Kept s t ∧ Record s t q p false y)) := by
  have recEq (b) : Record s t q p b y ↔
      Balance.check .fixed .all (account s.d b) (transfers s.d b q) t p = some y :=
    (Balance.result .fixed .all (account s.d b) (transfers s.d b q) t p y).symm
  simp only [observe,← linked_iff,← changed_iff,← kept_iff,recEq]
  cases linked s.d j <;> cases Outsider.clearTape s.d.x.move q t <;>
    cases replacement s t with
    | none => simp [guard]
    | some b => cases b <;> simp [guard]

theorem after_change {s j t} (a : Linked s.d j) (c : Changed s t) (q p) :
    observe s j t q p = PactQuorum.view s.d none .fixed .all q t p := by
  have file := (PactQuorum.transfer_iff s.d none t (afterFile s.d)).mpr
    ⟨joint_projection c a,rfl⟩
  rw [observe,PactQuorum.view,(linked_iff ..).mpr a,(changed_iff ..).mpr c,file]
  cases Outsider.clearTape s.d.x.move q t <;> rfl

theorem after_veto {s j t p} (a : Linked s.d j) (v : Usable s)
    (w : Whole s.d t) (no : p ∈ objectors s) (q k) (ok : Outsider.clearTape s.d.x.move q t = true) :
    observe s j t q k =
      Balance.check .fixed .all (account s.d false) (transfers s.d false q) t k := by
  have kept := (kept_iff ..).mpr ⟨w,(denied_iff ..).mp (veto v no t)⟩
  rw [observe,(linked_iff ..).mpr a,ok,kept]
  rfl

end Dogma.Cession.Votes.PactConcern
