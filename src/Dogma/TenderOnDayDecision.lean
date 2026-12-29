import Dogma.TenderOnDay




set_option autoImplicit false

namespace Dogma.Foreign.HelperBasis.TenderOnDay
open Actor PersonalOffer

def atPlace (x : Input) :=
  Standard.response .alternative x.places x.place == Evidence.yes

def AtPlace (x : Input) := Standard.Allowed .alternative x.places x.place

theorem place_iff (x) : atPlace x = true ↔ AtPlace x := by
  simp [atPlace,AtPlace,Standard.correct_iff]



def payment (x : Input) :=
  let r := x.file.frame
  Timing.timelyTender .alternative r.principal x.places (Timing.day x.file.due.day)
    ⟨r.asDebtor,x.place,false⟩

theorem payment_iff (x) : payment x = true ↔
    x.time.day = x.file.due.day ∧ Same x.file.frame ∧
    x.file.frame.proposal.what.units = x.file.frame.principal.units ∧ AtPlace x := by
  unfold payment
  rw [Timing.tender_iff]
  simp only [Timing.day,Same,AtPlace,Frame.asDebtor,Input.time]
  constructor
  · rintro ⟨a,b,q,u,p⟩
    exact ⟨Nat.le_antisymm b a,⟨q,Nat.le_of_eq u⟩,u,p⟩
  · rintro ⟨d,⟨q,_⟩,u,p⟩
    exact ⟨Nat.le_of_eq d.symm,Nat.le_of_eq d,q,u,p⟩

def fit (x : Input) :=
  let r := x.file.frame
  r.principal.debtor != r.principal.creditor && r.intact && r.remote &&
    r.principal.basis == Ground.agreement && cashBond r.principal &&
    payment x && !x.file.otherDefect

def Fit (x : Input) :=
  let r := x.file.frame
  r.principal.debtor ≠ r.principal.creditor ∧ r.intact = true ∧ Outsider r ∧
    r.principal.basis = .agreement ∧ r.principal.conduct = .doAct ∧
    (∃ k, r.principal.object = .money k) ∧ x.time.day = x.file.due.day ∧
    Same r ∧ r.proposal.what.units = r.principal.units ∧ AtPlace x ∧
    x.file.otherDefect = false

theorem fit_iff (x) : fit x = true ↔ Fit x := by
  simp [fit,Fit,cashBond_iff,remote_iff,payment_iff,and_assoc]





def inspectStory (f : File) (l : EndPoint) : Story → Option Interest
  | .fertilizer p => identify f l (.fertilizer p)
  | .housing _ => none
  | .securedCredit o a =>
    if o == f.frame.principal.debtor && decide (f.due.day ≤ a.defaultAt.day) &&
       leased a f.frame l then some .keepLease else none

def StoryFacts (f : File) (l : EndPoint) (k : Interest) : Story → Prop
  | .fertilizer p => ForBuyer f.frame p ∧ k = .forBuyer
  | .housing _ => False
  | .securedCredit o a =>
    o = f.frame.principal.debtor ∧ f.due.day ≤ a.defaultAt.day ∧
      LiveRisk a f.frame l ∧ k = .keepLease

theorem story_iff (f l k a) : inspectStory f l a = some k ↔ StoryFacts f l k a := by
  cases a with
  | fertilizer p => exact identify_iff f l k (.fertilizer p)
  | housing _ => simp [inspectStory,StoryFacts]
  | securedCredit o a =>
    simp only [inspectStory,StoryFacts]
    split <;> simp_all [leased_iff,and_assoc,eq_comm (a := k)]

def motive (f : File) (l : EndPoint) : Option Interest :=
  f.exhibit.bind fun e =>
    if !f.frame.assigned && e.debt == f.frame.principal && e.offer == f.frame.proposal
    then inspectStory f l e.story else none

def Initiative (f : File) (l : EndPoint) (k : Interest) :=
  ¬ Commissioned f.frame ∧ ∃ a,
    f.exhibit = some ⟨f.frame.principal,f.frame.proposal,a⟩ ∧ StoryFacts f l k a

theorem motive_iff (f l k) : motive f l = some k ↔ Initiative f l k := by
  simp only [motive,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨b,o,a⟩,e,h⟩
    split at h
    · rename_i g
      simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at g
      obtain ⟨⟨n,rfl⟩,rfl⟩ := g
      exact ⟨by simp [← assigned_iff,n],a,e,(story_iff ..).mp h⟩
    · contradiction
  · rintro ⟨n,a,e,g⟩
    refine ⟨_,e,?_⟩
    have u := Bool.eq_false_iff.mpr (mt (assigned_iff _).mp n)
    simp [u,story_iff,g]

def attributionOnDay (f : File) (l : EndPoint) : Assessment :=
  match motive f l with
  | some k => .excludesInStrictSense k
  | none => .unaddressed

def Attribution (f : File) (l : EndPoint) : Assessment → Prop
  | .excludesInStrictSense k => Initiative f l k
  | .unaddressed => ¬∃ k, Initiative f l k

theorem attribution_iff (f l a) : attributionOnDay f l = a ↔ Attribution f l a := by
  cases a <;> simp only [Attribution,← motive_iff] <;>
    cases h : motive f l <;> simp [attributionOnDay,h]



def reasonOnDay (v : Reading) (f : File) (l : EndPoint) : Option Reason :=
  if f.frame.assigned then some .order else
    (motive f l).bind fun k =>
      if v == Reading.examples || k == Interest.keepLease then some (reason k) else none

def By (v : Reading) (f : File) (l : EndPoint) : Reason → Prop
  | .order => Commissioned f.frame
  | .overdue => False
  | .loss => Initiative f l .keepLease
  | .management => v = .examples ∧ Initiative f l .forBuyer

theorem noHome (f l) : ¬ Initiative f l .keepHome := by
  rintro ⟨_,a,_,g⟩
  cases a <;> simp [StoryFacts] at g

theorem reason_iff (v f l a) : reasonOnDay v f l = some a ↔ By v f l a := by
  have nh := mt (motive_iff f l .keepHome).mp (noHome f l)
  cases q : f.frame.assigned
  · cases i : motive f l with
    | none => cases a <;> simp [By,reasonOnDay,← motive_iff,← assigned_iff,q,i]
    | some k =>
      cases k <;> cases v <;> cases a <;>
        simp_all [By,reasonOnDay,reason,← motive_iff,← assigned_iff]
  · have n (k : Interest) : ¬Initiative f l k := fun h => h.1 ((assigned_iff _).mp q)
    cases a <;> simp [By,reasonOnDay,n,← assigned_iff,q]

def BasisOnDay (v : Reading) (f : File) (l : EndPoint) :=
  Commissioned f.frame ∨ Initiative f l .keepLease ∨
    (v = .examples ∧ Initiative f l .forBuyer)

theorem basis_iff (v f l) : (reasonOnDay v f l).isSome = true ↔ BasisOnDay v f l := by
  rw [Option.isSome_iff_exists]
  simp only [reason_iff,BasisOnDay]
  constructor
  · rintro ⟨a,g⟩
    cases a with
    | order => exact Or.inl g
    | overdue => exact False.elim g
    | loss => exact Or.inr (Or.inl g)
    | management => exact Or.inr (Or.inr g)
  · rintro (g|g|g)
    · exact ⟨.order,g⟩
    · exact ⟨.loss,g⟩
    · exact ⟨.management,g⟩

def modeOnDay (v : Reading) (f : File) (l : EndPoint) : Modality :=
  if !f.personal.isEmpty then .mayDecline
  else if (reasonOnDay v f l).isSome then .required else .unresolved

def Force (v : Reading) (f : File) (l : EndPoint) : Modality → Prop
  | .required => f.personal = [] ∧ BasisOnDay v f l
  | .mayDecline => f.personal ≠ []
  | .unresolved => f.personal = [] ∧ ¬ BasisOnDay v f l
  | _ => False

theorem mode_iff (v f l m) : modeOnDay v f l = m ↔ Force v f l m := by
  cases p : f.personal <;> cases m <;> cases r : reasonOnDay v f l <;>
    simp [modeOnDay,p,List.isEmpty,Force,← basis_iff,r]

end Dogma.Foreign.HelperBasis.TenderOnDay
