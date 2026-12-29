import Dogma.AssignorDutyHistory
import Dogma.CessionObjections
import Dogma.CessionDates
set_option autoImplicit false
namespace Dogma.Cession.AssignorDuty
open Warranty.Behaviour


def Order.state (o : Order) : Mail.State :=
  {first := o.move.old, current := o.share.acquired, history := [o.move]}

def passEntry (a : Sale) : Item Mail.Action :=
  ⟨a.move.id,a.move.deal,a.move.date,.pass a.move (.agreement a.terms) a.permitted⟩



theorem mail_iff {a cut o} (d : duty a cut = some o) (b : Mail.Box) :
    Mail.review a.right b cut [passEntry a] = some o.state ↔ o.share.prior.b.units = 0 := by
  obtain ⟨t,e,g⟩ := (duty_iff ..).mp d
  have p := (passed_iff ..).mpr g
  have same := g.1
  change change a.right ⟨a.move,.agreement a.terms,some a.move.date⟩ a.move.date a.permitted =
    some o.share at p
  simp [Mail.review,List.filter,passEntry,t,Trace.ordered,Mail.run,Mail.next,Mail.beginAt,
    Mail.transfer,p,Order.state,e,same.1,same.2.2.2.1]



structure Issue where
  about : Move
  objection : Key
  plea : Defence.Plea
  origin : Option Act
  deriving Repr, DecidableEq

structure Submission where
  about : Move
  objection : Key
  author : Person
  recipient : Person
  time : Moment
  deriving Repr, DecidableEq


def defence (o : Order) (i : Issue) (b : Mail.Box) (mode : Defence.Reading) (t : Moment) :=
  i.about == o.move && Mail.sequenceOK b o.move t &&
  Defence.reply mode o.state b i.plea o.move.next t

def Available (o : Order) (i : Issue) (b : Mail.Box) (mode : Defence.Reading) (t : Moment) :=
  i.about = o.move ∧ Mail.ConsistentDates b o.move t ∧
  Defence.Existing i.plea o.state o.move.next t ∧ i.plea.against = o.move.old ∧
  o.move.old ≠ o.move.next ∧
  (∀ d ∈ Defence.arrivals b [o.move] t, i.plea.arisen.through d = true) ∧
  (mode = .basis ∨ ∀ d ∈ Defence.arrivals b [o.move] t, i.plea.available.through d = true)

theorem defence_iff (o i b mode t) : defence o i b mode t = true ↔ Available o i b mode t := by
  simp [defence,Available,Mail.sequence_iff,Defence.reply_iff,Order.state,and_assoc]


def addressed (o : Order) (i : Issue) (s : Submission) (t : Moment) :=
  s.about == o.move && i.about == o.move && s.objection == i.objection &&
    s.author == o.move.debtor && s.recipient == o.move.next &&
    o.move.date.through s.time && s.time.through t

def Filed (o : Order) (i : Issue) (s : Submission) (t : Moment) :=
  s.about = o.move ∧ i.about = o.move ∧ s.objection = i.objection ∧
  s.author = o.move.debtor ∧ s.recipient = o.move.next ∧
  o.move.date.through s.time = true ∧ s.time.through t = true

def submitted (o : Order) (i : Issue) (s : Option Submission) (t : Moment) :=
  s.any fun z => addressed o i z t

theorem submitted_iff (o i s t) : submitted o i s t = true ↔
    ∃ z, s = some z ∧ Filed o i z t := by
  cases s <;> simp [submitted,Option.any,addressed,Filed,and_assoc]



def effective (o : Order) (i : Issue) (b : Mail.Box) (mode : Defence.Reading)
    (s : Option Submission) (t : Moment) :=
  s.any fun z => addressed o i z t && i.plea.learned.through z.time &&
    defence o i b mode z.time

theorem effective_iff (o i b mode s t) : effective o i b mode s t = true ↔
    ∃ z, s = some z ∧ Filed o i z t ∧ i.plea.learned.through z.time = true ∧
      Available o i b mode z.time := by
  cases s <;> simp [effective,Option.any,addressed,Filed,defence_iff,and_assoc]

theorem raised_iff (o i b mode s t) : effective o i b mode s t = true ↔
    ∃ z, s = some z ∧ Filed o i z t ∧ Mail.ConsistentDates b o.move z.time ∧
      i.plea.against = o.move.old ∧ o.move.old ≠ o.move.next ∧
      Defence.raised mode o.state b i.plea o.move.next z.time t = true := by
  rw [effective_iff]
  constructor
  · rintro ⟨z,e,f,k,g⟩
    have v := ((Bool.and_eq_true ..).mp ((defence_iff ..).mpr g)).2
    exact ⟨z,e,f,g.2.1,g.2.2.2.1,g.2.2.2.2.1,
      (Defence.raised_iff ..).mpr ⟨f.2.2.2.2.2.2,k,.inl v⟩⟩
  · rintro ⟨z,e,f,g,w,n,h⟩
    obtain ⟨_,k,r⟩ := (Defence.raised_iff ..).mp h
    have reply : Defence.reply mode o.state b i.plea o.move.next z.time = true := by
      rcases r with r | c | l
      · exact r
      · simp [Defence.carried,Order.state,Defence.along] at c
      · exact False.elim (n (w.symm.trans ((Defence.returned_iff ..).mp l).2.1))
    exact ⟨z,e,f,k,(defence_iff ..).mp (by simp [defence,f.2.1,Mail.sequence_iff,g,reply])⟩



def linked (a : Sale) (rs : List Risk) (t v : Moment) (xs : List EvidenceOfAction)
    (i : Issue) :=
  (hits a (rs.filter fun r => r.objection == i.objection) t v xs).filter fun x =>
    i.about == a.move && i.origin == some (act x) && x.time.through i.plea.arisen

theorem linked_iff (a rs t v xs i x) :
    x ∈ linked a rs t v xs i ↔
    Active a t ∧ (∃ r ∈ rs, r.objection = i.objection ∧ x ∈ possible a.move r xs t v) ∧
    i.about = a.move ∧ i.origin = some (act x) ∧ x.time.through i.plea.arisen = true := by
  simp only [linked,List.mem_filter,hits_iff,beq_iff_eq,Bool.and_eq_true,and_assoc]


theorem file_iff {a cut o} (d : duty a cut = some o)
    (whole : o.share.prior.b.units = 0) (i b mode s t) :
    effective o i b mode s t = true ↔
    ∃ z, s = some z ∧ Filed o i z t ∧ Mail.ConsistentDates b o.move z.time ∧
      i.plea.against = o.move.old ∧ o.move.old ≠ o.move.next ∧
      Defence.file .notified mode a.right b [passEntry a] i.plea o.move.next z.time t =
        some true := by
  have back (z) (f : Filed o i z t) : duty a z.time = some o := by
    obtain ⟨_,e,k⟩ := (duty_iff ..).mp d
    exact (duty_iff ..).mpr ⟨e ▸ f.2.2.2.2.2.1,e,k⟩
  rw [raised_iff]
  constructor
  · rintro ⟨z,e,f,g,w,n,p⟩
    refine ⟨z,e,f,g,w,n,?_⟩
    rw [Defence.file,(mail_iff (back z f) b).mpr whole]
    exact congrArg some p
  · rintro ⟨z,e,f,g,w,n,p⟩
    rw [Defence.file,(mail_iff (back z f) b).mpr whole] at p
    exact ⟨z,e,f,g,w,n,Option.some.inj p⟩

structure File where
  rules : List Risk
  records : List EvidenceOfAction
  complete : Bool
  issue : Issue
  mail : Mail.Box
  reading : Defence.Reading
  filing : Option Submission



structure Report where
  order : Order
  facts : List Act
  witnesses : List EvidenceOfAction
  breach : Evidence
  available : Bool
  submitted : Bool
  effective : Bool
  sources : List EvidenceOfAction
  deriving Repr, DecidableEq

def answer (a : Sale) (t v : Moment) (f : File) (o : Order) : Report :=
  let can := defence o f.issue f.mail f.reading t
  {order := o, facts := sample a.move t v f.records,
   witnesses := hits a f.rules t v f.records,
   breach := assess a f.rules t v f.records f.complete, available := can,
   submitted := submitted o f.issue f.filing t,
   effective := effective o f.issue f.mail f.reading f.filing t,
   sources := if sound a.move t v f.records && can then
     linked a f.rules t v f.records f.issue else []}



def review (a : Sale) (t v : Moment) (f : File) :=
  (duty a t).map (answer a t v f)

def reviewShown (a : Sale) (proof : Option Moment) (t v : Moment) (f : File) :=
  (shown a proof t v).map (answer a t v f)

theorem review_iff (a t v f y) : review a t v f = some y ↔
    duty a t = some y.order ∧ y = answer a t v f y.order := by
  cases h : duty a t with
  | none => simp [review,h]
  | some o =>
    rw [review,h]
    constructor
    · intro e
      cases e
      exact ⟨rfl,rfl⟩
    · rintro ⟨k,j⟩
      rw [Option.some.inj k]
      exact congrArg some j.symm

theorem reviewShown_iff (a proof t v f y) : reviewShown a proof t v f = some y ↔
    review a t v f = some y ∧ t.through v = true ∧
    ∃ d, proof = some d ∧ a.move.date.through d = true ∧ d.through v = true := by
  rw [review_iff,reviewShown]
  cases h : shown a proof t v with
  | none =>
    refine ⟨by simp,fun ⟨⟨k,_⟩,l⟩ => ?_⟩
    have q := (shown_iff ..).mpr ⟨k,l⟩
    rw [h] at q
    contradiction
  | some o =>
    obtain ⟨k,w⟩ := (shown_iff ..).mp h
    constructor
    · intro e
      cases e
      exact ⟨⟨k,rfl⟩,w⟩
    · rintro ⟨⟨d,j⟩,_⟩
      rw [Option.some.inj (k.symm.trans d)]
      exact congrArg some j.symm

theorem invariant (a t v f) :
    (review a t v f).map Report.order = duty a t := by
  cases h : duty a t <;> simp [review,h,answer]



theorem survives {a t v f y} (h : review a t v f = some y)
    {u : Moment} (p : t.through u = true) (w g) :
    ∃ z, review a u w g = some z ∧ z.order = y.order := by
  have d := onward ((review_iff ..).mp h).1 p
  exact ⟨answer a u w g y.order,by rw [review,d]; rfl,rfl⟩

theorem report_iff {a t v f y} (h : review a t v f = some y) (b : Bool) :
    y.breach.allows b = true ↔ ∃ ws, Fits a.move t v f.records f.complete ws ∧
      broken a f.rules t ws = b := by
  obtain ⟨k,j⟩ := (review_iff ..).mp h
  rw [j]
  exact completions ⟨_,k⟩ _ _ _ _ _

theorem source_iff {a t v f y} (h : review a t v f = some y) (x) :
    x ∈ y.sources ↔ sound a.move t v f.records = true ∧
      Available y.order f.issue f.mail f.reading t ∧
      (∃ r ∈ f.rules, r.objection = f.issue.objection ∧ x ∈ possible a.move r f.records t v) ∧
      f.issue.about = a.move ∧ f.issue.origin = some (act x) ∧ x.time.through f.issue.plea.arisen = true := by
  obtain ⟨k,j⟩ := (review_iff ..).mp h
  have l : Active a t := ⟨_,k⟩
  rw [j]
  simp only [answer]
  split
  · rename_i q
    obtain ⟨s,r⟩ := (Bool.and_eq_true ..).mp q
    simp [linked_iff,l,s,←defence_iff,r]
  · rename_i q
    simp only [List.not_mem_nil,false_iff,←defence_iff]
    exact fun p => q ((Bool.and_eq_true ..).mpr ⟨p.1,p.2.1⟩)

theorem without_filing (a t v f) :
    review a t v {f with filing := none} =
      (review a t v f).map (fun y => {y with submitted := false, effective := false}) := by
  cases h : duty a t <;> rw [review,review,h] <;> rfl

end Dogma.Cession.AssignorDuty
