import Dogma.NoticeRevision




set_option autoImplicit false

namespace Dogma.Personal.Alert.NoticeRevision
open Arrangement Arrangement.Source
open Surplus (Brief Review Facts Available Reply)
open Transfer.SuretyOutcome (Cover Joint)
open Secondary.Triangle (Money)

abbrev Pick := Option Edition


def governed (s : Input) (p : Pick) := governing s.file (p.map Edition.pact)

def listed (s : Input) (p : Pick) : File := {governed s p with agreement := false}

def Exempt (p : Pick) (d : Defect) := ∃ e, p = some e ∧ d.id ∈ e.pact.exceptFor
def Saved (p : Pick) := ∃ e, p = some e ∧ e.pact.retain = true

def answer (s : Input) (p : Pick) :=
  Arrangement.report s.basis s.view (atPayment (governed s p))

def update (s : Input) (p : Pick) (b : Brief) :=
  {b with instruction := advice (answer s p)}


def finish (c : Cover) (a : Joint) (s : Input) (p : Pick) (z : Transfer.Result) : Review :=
  let lost := (answer s p).lostIssues
  ⟨z,update s p (Surplus.brief c a.previous s.file s.basis s.view),lost,
    s.file.issues.filter (fun d => d.available.earlier s.file.stop && decide (d ∉ lost))⟩

def applyOne {α β : Type} (c : Cover) (s : Input) (raw : Option α)
    (act : Pick → α → β) : Option (Pick × β) := do
  let p ← choice c s
  if s.filing = Portion.filing c s.file then
    raw.map fun x => (p,act p x)
  else none

theorem applyOne_iff {α β : Type} (c s) (raw : Option α) (act : Pick → α → β) (p b) :
    applyOne c s raw act = some (p,b) ↔ Selected c s p ∧
      Portion.Presented c s.file s.filing ∧ ∃ x, raw = some x ∧ b = act p x := by
  simp only [applyOne,bind,Option.bind_eq_some,Selected,← select_iff,← Portion.filing_iff,choice]
  split
  · next h =>
    simp only [h,true_and,Option.map_eq_some',Prod.mk.injEq]
    constructor
    · rintro ⟨q,g,x,j,rfl,rfl⟩
      exact ⟨g,x,j,rfl⟩
    · rintro ⟨g,x,j,rfl⟩
      exact ⟨_,g,_,j,rfl,rfl⟩
  · next h => simp [h]


def prepare (c : Cover) (birth : Moment) (ps : List Money) (ok : Evidence) (s : Input) :=
  applyOne c s (Surplus.ask c birth ps ok s.file s.basis s.view) (update s)


def verdict (c : Cover) (a : Joint) (s : Input) :=
  applyOne c s ((Portion.review c a s.file s.basis s.view).map Review.title) (finish c a s)

def Ready (c : Cover) (birth : Moment) (ps : List Money) (ok : Evidence) (s : Input) (p : Pick) :=
  Selected c s p ∧ Portion.Presented c s.file s.filing ∧ Facts c birth ps ok s.file

theorem prepare_iff (c birth ps ok s p b) :
    prepare c birth ps ok s = some (p,b) ↔ Ready c birth ps ok s p ∧
      b = update s p (Surplus.brief c ps s.file s.basis s.view) := by
  simp only [prepare,applyOne_iff,Surplus.ask_iff,Ready,and_assoc,exists_and_left,exists_eq_left]

theorem verdict_iff (c a s p y) :
    verdict c a s = some (p,y) ↔ Selected c s p ∧ Portion.Presented c s.file s.filing ∧
      Portion.Linked c a s.file y.title ∧ y = finish c a s p y.title := by
  rw [verdict,applyOne_iff]
  simp only [Portion.title_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨_,k,h⟩ => by subst y; exact ⟨k,rfl⟩,fun ⟨k,h⟩ => ⟨_,k,h⟩⟩

theorem same_instruction {c a s p y} (h : verdict c a s = some (p,y)) :
    prepare c a.birth a.previous a.complete s = some (p,y.initial) := by
  obtain ⟨u,v,l,r⟩ := (verdict_iff ..).mp h
  exact (prepare_iff ..).mpr ⟨⟨u,v,l.1⟩,congrArg Review.initial r⟩

theorem rights {c birth ps ok s p b} (h : prepare c birth ps ok s = some (p,b)) :
    b.canInform = true ∧
    (b.canJoin = true ↔ ∃ i t, s.file.p.suit = some (i,t) ∧
      s.file.p.called.through t = true ∧ t.earlier s.file.stop = true) ∧
    (b.notified = true ↔ Portion.Trigger c s.file s.basis) ∧
    Surplus.Measured c (Surplus.strictPart ps s.file) s.file b.prior ∧
    Surplus.Measured c ps s.file b.inclusive := by
  obtain ⟨⟨_,_,u⟩,rfl⟩ := (prepare_iff ..).mp h
  have base := (Surplus.ask_iff c birth ps ok s.file s.basis s.view _).mpr ⟨u,rfl⟩
  obtain ⟨i,j,n⟩ := Surplus.notified base
  exact ⟨i,j,n.trans (Portion.trigger_iff u s.basis),(Surplus.sums base).1,(Surplus.sums base).2.1⟩

theorem title_iff (c a s p z) :
    (∃ y, verdict c a s = some (p,y) ∧ y.title = z) ↔
    Selected c s p ∧ Portion.Presented c s.file s.filing ∧ Portion.Linked c a s.file z := by
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨u,v,l,_⟩ := (verdict_iff ..).mp h
    exact ⟨u,v,l⟩
  · rintro ⟨u,v,l⟩
    exact ⟨finish c a s p z,(verdict_iff ..).mpr ⟨u,v,l,rfl⟩,rfl⟩

theorem payment {c a s p y} (h : verdict c a s = some (p,y)) :
    s.file.stop = a.actual.time ∧ y.title.date = a.actual.time ∧
    y.title.successor = {c.original with creditor := c.i.surety, units := OriginalReceipt.booked c a} ∧
    y.title.terms = c.terms ∧ 0 < y.title.successor.units ∧
    y.title.held + y.title.successor.units = Papers.Listing.Bundle.unpaid c a := by
  obtain ⟨_,_,⟨_,tr,t,_,_⟩,_⟩ := (verdict_iff ..).mp h
  obtain ⟨q,time,terms,pos,_,_,sum,_⟩ := OriginalReceipt.amounts ((OriginalReceipt.transfer_iff ..).mpr tr)
  exact ⟨t,time,q,terms,pos,sum⟩

theorem available_iff (s p d) :
    Available (listed s p) d ↔ Available s.file d ∧ ¬ Exempt p d := by
  cases p <;> simp [listed,governed,governing,Exempt,Available,List.mem_filter,
    and_assoc,and_left_comm,and_comm]

theorem listed_facts {c birth ps ok s p} (h : Ready c birth ps ok s p) :
    Facts c birth ps ok (listed s p) := by
  have b := h.2.2
  cases p with
  | none =>
    exact ⟨b.names,b.complete,b.born,b.ordered,b.payments,b.called,b.suit,b.positive,
      b.cover,b.events,b.issues,b.papers,rfl⟩
  | some e =>
    exact ⟨b.names,b.complete,b.born,b.ordered,b.payments,b.called,b.suit,b.positive,
      b.cover,b.events,Surplus.filterOnce _ b.issues (fun d => decide (d.id ∉ e.pact.exceptFor)),
      b.papers,rfl⟩

theorem listed_ask {c birth ps ok s p b} (h : prepare c birth ps ok s = some (p,b)) :
    Surplus.ask c birth ps ok (listed s p) s.basis s.view = some b := by
  obtain ⟨r,rfl⟩ := (prepare_iff ..).mp h
  apply (Surplus.ask_iff ..).mpr
  exact ⟨listed_facts r,by cases p <;> rfl⟩

theorem service {c birth ps ok s p} (h : Ready c birth ps ok s p) :
    Surplus.Served s.basis (listed s p) ↔ Portion.Trigger c s.file s.basis := by
  rw [Portion.trigger_iff (listed_facts h)]
  cases p <;> rfl

def Duty (c : Cover) (s : Input) (p : Pick) (d : Defect) :=
  Portion.Trigger c s.file s.basis ∧ Available s.file d ∧ ¬ Exempt p d

theorem duty {c birth ps ok s p b} (h : prepare c birth ps ok s = some (p,b)) (d) :
    d ∈ b.instruction.mustTell ↔ Duty c s p d := by
  rw [Surplus.duty (listed_ask h),service ((prepare_iff ..).mp h).1,available_iff]
  rfl

theorem duty_iff (c birth ps ok s p d) :
    (∃ b, prepare c birth ps ok s = some (p,b) ∧ d ∈ b.instruction.mustTell) ↔
      Ready c birth ps ok s p ∧ Duty c s p d := by
  constructor
  · rintro ⟨b,h,m⟩
    exact ⟨((prepare_iff ..).mp h).1,(duty h d).mp m⟩
  · rintro ⟨r,due⟩
    have h := (prepare_iff c birth ps ok s p _).mpr ⟨r,rfl⟩
    exact ⟨_,h,(duty h d).mpr due⟩

theorem omission {c birth ps ok s p b} (h : prepare c birth ps ok s = some (p,b)) (d) :
    d ∈ b.instruction.notTold ↔ Duty c s p d ∧ ¬ Reply s.file d.available d.id s.file.told := by
  rw [Surplus.omission (listed_ask h),service ((prepare_iff ..).mp h).1,available_iff,Duty]
  cases p <;> simp only [and_assoc] <;> rfl

theorem papers {c birth ps ok s p b} (h : prepare c birth ps ok s = some (p,b)) (g) :
    (g ∈ b.instruction.mustSend ↔ Portion.Trigger c s.file s.basis ∧
      Portion.Relevant (listed s p) s.view g) ∧
    (g ∈ b.instruction.notSent ↔ Portion.Trigger c s.file s.basis ∧
      Portion.Withheld (listed s p) s.view g) := by
  rw [Portion.papers_iff (listed_ask h),Portion.withheld_iff (listed_ask h),
    service ((prepare_iff ..).mp h).1]
  exact ⟨Iff.rfl,Iff.rfl⟩



theorem breach_iff (c a s p z d) :
    (∃ y, verdict c a s = some (p,y) ∧ y.title = z ∧ d ∈ y.initial.instruction.notTold) ↔
    Selected c s p ∧ Portion.Presented c s.file s.filing ∧ Portion.Linked c a s.file z ∧
    Duty c s p d ∧ ¬ Reply s.file d.available d.id s.file.told := by
  constructor
  · rintro ⟨y,h,rfl,m⟩
    obtain ⟨u,v,l,_⟩ := (verdict_iff ..).mp h
    exact ⟨u,v,l,(omission (same_instruction h) d).mp m⟩
  · rintro ⟨u,v,l,k⟩
    obtain ⟨y,h,e⟩ := (title_iff ..).mpr ⟨u,v,l⟩
    exact ⟨y,h,e,(omission (same_instruction h) d).mpr k⟩

theorem loss {c a s p y} (h : verdict c a s = some (p,y)) (d) :
    d ∈ y.lost ↔ Duty c s p d ∧ ¬ Saved p ∧ Surplus.Gap s.view y.initial.instruction d := by
  have pre := same_instruction h
  obtain ⟨_,_,l,eq⟩ := (verdict_iff ..).mp h
  rw [← duty pre,congrArg Review.lost eq,congrArg Review.initial eq]
  change d ∈ (answer s p).lostIssues ↔ d ∈ (answer s p).mustTell ∧ ¬ Saved p ∧
    Surplus.Gap s.view (advice (answer s p)) d
  by_cases sv : Saved p
  · have ag : (atPayment (governed s p)).agreement = true := by
      obtain ⟨e,rfl,k⟩ := sv
      exact k
    simp [answer,Arrangement.survive _ _ _ ag,sv]
  · have ag : (atPayment (governed s p)).agreement = false := by
      cases p with
      | none => exact l.1.standard
      | some e => exact Bool.eq_false_iff.mpr fun h => sv ⟨e,rfl,h⟩
    let f := atPayment (governed s p)
    change d ∈ f.issues.filter (excludedBy s.basis s.view f) ↔
      d ∈ needs s.basis f ∧ ¬ Saved p ∧ _
    rw [List.mem_filter,Surplus.gap_iff _ _ _ _ ag,needs,List.mem_filter,and_iff_right sv,and_assoc]
    rfl

def Barred (c : Cover) (s : Input) (p : Pick) (d : Defect) :=
  Duty c s p d ∧ ¬ Saved p ∧ Portion.Shortfall (listed s p) s.view d

theorem protection {c a s p y} (h : verdict c a s = some (p,y)) (d) :
    (d ∈ y.lost ↔ Barred c s p d) ∧
    (d ∈ y.kept ↔ Available s.file d ∧ ¬ Barred c s p d) := by
  have pre := same_instruction h
  have exactLoss : d ∈ y.lost ↔ Barred c s p d := by
    rw [loss h,Portion.shortfall_iff (listed_ask pre),service ((prepare_iff ..).mp pre).1,Barred]
    exact and_congr_right fun due => and_congr_right fun _ => and_iff_right due.1
  refine ⟨exactLoss,?_⟩
  have eq := ((verdict_iff ..).mp h).2.2.2
  rw [← exactLoss,congrArg Review.kept eq,congrArg Review.lost eq]
  simp only [finish,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,Available,and_assoc]



def contest (c : Cover) (a : Joint) (s : Input) (r : Item Bond) (d : Defect) : Option (Pick × Bool) :=
  (verdict c a s).bind fun (p,y) =>
    if Portion.Later c a s.file r ∧ r.what = y.title.successor ∧
       d ∈ s.file.issues ∧ d.available.earlier s.file.stop = true
    then some (p,decide (d ∈ y.kept)) else none

def Scope (c : Cover) (a : Joint) (s : Input) (r : Item Bond) (d : Defect) (p : Pick) :=
  Selected c s p ∧ Portion.Presented c s.file s.filing ∧ Portion.Later c a s.file r ∧
    Portion.Scope c a s.file r.what d

theorem contest_iff (c a s r d p k) :
    contest c a s r d = some (p,k) ↔
      Scope c a s r d p ∧ (k = true ↔ ¬ Barred c s p d) := by
  rw [contest,Option.bind_eq_some,Scope,← Portion.scope_iff c a s.file s.basis s.view]
  constructor
  · rintro ⟨⟨u,y⟩,h,g⟩
    dsimp only at g
    split at g
    · next cond =>
      obtain ⟨after,same,av⟩ := cond
      cases g
      obtain ⟨sel,doc,link,_⟩ := (verdict_iff ..).mp h
      obtain ⟨base,review,eq⟩ := Option.map_eq_some'.mp
        ((Portion.title_iff c a s.file s.basis s.view _).mpr link)
      exact ⟨⟨sel,doc,after,base,review,by rw [eq,same],av⟩,
        ((show decide (d ∈ y.kept) = true ↔ d ∈ y.kept by simp)).trans ((protection h d).2.trans (and_iff_right av))⟩
    · contradiction
  · rintro ⟨⟨sel,doc,after,base,review,same,av⟩,k0⟩
    have link := (Portion.title_iff ..).mp (Option.map_eq_some'.mpr ⟨base,review,rfl⟩)
    obtain ⟨y,h,title⟩ := (title_iff ..).mpr ⟨sel,doc,link⟩
    refine ⟨(p,y),h,?_⟩
    dsimp only
    rw [if_pos ⟨after,by rw [title,same],av⟩]
    have m := ((protection h d).2.trans (and_iff_right av)).trans k0.symm
    cases k <;> simp [m]

theorem outside_iff (c a s r d) :
    contest c a s r d = none ↔ ¬ ∃ p, Scope c a s r d p := by
  constructor
  · rintro h ⟨p,g⟩
    by_cases b : Barred c s p d
    · have k := (contest_iff c a s r d p false).mpr ⟨g,by simp [b]⟩
      rw [h] at k
      contradiction
    · have k := (contest_iff c a s r d p true).mpr ⟨g,by simp [b]⟩
      rw [h] at k
      contradiction
  · intro bad
    cases h : contest c a s r d with
    | none => rfl
    | some pair =>
      obtain ⟨p,k⟩ := pair
      exact (bad ⟨_,((contest_iff ..).mp h).1⟩).elim

end Dogma.Personal.Alert.NoticeRevision
