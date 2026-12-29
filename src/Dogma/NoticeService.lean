import Dogma.NoticeServiceCover




set_option autoImplicit false
namespace Dogma.Repeat.NoticeService
open NoticeThing (Transfer Notice Letter Mail Report Receipt)
open Accepted.Completion (Scope)

structure Duty where
  about : Notice
  since : Moment
  deriving Repr, DecidableEq

def arise (x : Transfer) (b : Background) (e : Stage) : Option Duty := do
  let u ← e.endedAt
  if covered x b u then some ⟨x.notice,u⟩ else none

def Required (x : Transfer) (b : Background) (e : Stage) (d : Duty) :=
  e.endedAt = some d.since ∧ Protected x b d.since ∧ d.about = x.notice

theorem arise_iff (x b e d) : arise x b e = some d ↔ Required x b e d := by
  cases d with
  | mk a t =>
    unfold arise Required
    cases e.endedAt with
    | none => simp
    | some u =>
      cases k : covered x b u <;> simp [← covered_iff,eq_comm (a:=x.notice),k]
      · rintro rfl
        simp [k]
      · constructor
        · rintro ⟨rfl,rfl⟩
          exact ⟨rfl,k,rfl⟩
        rintro ⟨rfl,_,rfl⟩
        exact ⟨rfl,rfl⟩

def subsequent (d : Duty) (s : Mail) :=
  d.since.through s.asOf && s.letters.all fun l => d.since.earlier l.message.sent.time

def Checked (d : Duty) (s : Mail) :=
  NoticeThing.Checked d.about s ∧ d.since.through s.asOf = true ∧
    ∀ l ∈ s.letters, d.since.earlier l.message.sent.time = true

def review (o : Option Duty) (s : Mail) : Option Report := do
  let d ← o
  if NoticeThing.valid d.about s && subsequent d s then some (NoticeThing.report d.about s)
  else none

theorem review_iff (o s r) :
    review o s = some r ↔ ∃ d, o = some d ∧ Checked d s ∧ r = NoticeThing.report d.about s := by
  cases o with
  | none => simp [review]
  | some d =>
    simp only [review,Option.bind_eq_bind,Option.bind,Option.some.injEq,exists_eq_left]
    have test : (NoticeThing.valid d.about s && subsequent d s) = true ↔ Checked d s := by
      simp [Checked,NoticeThing.valid_iff,subsequent,List.all_eq_true]
    split
    · next h => simp [(test.mp h),eq_comm]
    · next h => simp [mt test.mpr h]



def attempts (s : Mail) :=
  (s.letters.filter fun l => Immediate.visible s.asOf l.message).map
    fun l => (l,NoticeThing.receipt s l)

theorem attempts_iff (s l q) :
    (l,q) ∈ attempts s ↔ l ∈ s.letters ∧ l.message.sent.time.through s.asOf = true ∧
      q = NoticeThing.receipt s l := by
  simp [attempts,List.mem_map,List.mem_filter,Immediate.visible,and_assoc,eq_comm (a:=q)]
  constructor
  · rintro ⟨a,m,h,rfl,z⟩
    exact ⟨m,h,z⟩
  rintro ⟨m,h,z⟩
  exact ⟨_,m,h,rfl,z⟩

structure Row where
  event : Option Stage
  background : Option Personal.NewParty.Status
  duty : Option Duty
  observed : List (Letter × Receipt)
  mail : Option Report
  deriving Repr, DecidableEq

def result (e : Option Stage) (p : Option Personal.NewParty.Status) (d : Option Duty) (s : Mail) :
    Row := ⟨e,p,d,attempts s,review d s⟩

inductive Input where
  | prior (i : NoticeThing.Input)
  | act (v : Scope) (x : Transfer) (b : Background := .ordinary)

def original (i : NoticeThing.Input) :=
  (NoticeThing.duty i).map fun n => Duty.mk n n.time




def evaluate (i : Input) (s : Mail) : List Row :=
  match i with
  | .prior old => [result none none (original old) s]
  | .act v x b => (stages v x s.asOf).map fun e => result (some e) (status x b) (arise x b e) s

def Permitted (v : Scope) (x : Transfer) (b : Background) (s : Mail) (y : Row) :=
  ∃ e, Describes v x s.asOf e ∧ y.event = some e ∧ y.background = status x b ∧
    (∀ d, y.duty = some d ↔ Required x b e d) ∧
    y.observed = attempts s ∧
    ∀ r, y.mail = some r ↔ ∃ d, y.duty = some d ∧ Checked d s ∧ r = NoticeThing.report d.about s

private theorem option_ext {α : Type} (a b : Option α)
    (h : ∀ d, a = some d ↔ b = some d) : a = b := by
  cases a with
  | some d => exact ((h d).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some d => exact (h d).mpr rfl

theorem graph (v x b s y) : y ∈ evaluate (.act v x b) s ↔ Permitted v x b s y := by
  simp only [evaluate,List.mem_map,stages_iff,Permitted]
  constructor
  · rintro ⟨e,h,rfl⟩
    exact ⟨e,h,rfl,rfl,arise_iff x b e,rfl,fun _ => review_iff ..⟩
  rintro ⟨e,h,p,q,u,w,z⟩
  have d := option_ext _ (arise x b e) (fun j => (u j).trans (arise_iff ..).symm)
  have m := option_ext _ (review y.duty s) (fun j => (z j).trans (review_iff ..).symm)
  refine ⟨e,h,?_⟩
  rw [d] at m
  cases y
  simp only [result] at *
  rw [p,q,d,w,m]



def Grounds (v : Scope) (x : Transfer) (b : Background) (t : Moment) (d : Duty) :=
  Facts x t ∧ Ends v x t ∧ Protected x b (point v x) ∧ d = ⟨x.notice,point v x⟩

theorem duty_iff (v x b s y d) :
    y ∈ evaluate (.act v x b) s ∧ y.duty = some d ↔
    Grounds v x b s.asOf d ∧
      y = result (some (stage v x (some true) .ended)) (status x b) (some d) s := by
  simp only [evaluate,List.mem_map]
  constructor
  · rintro ⟨⟨e,m,rfl⟩,h⟩
    change arise x b e = some d at h
    obtain ⟨atEnd,g,n⟩ := (arise_iff ..).mp h
    obtain ⟨f,a,u,rfl⟩ := (completion_iff ..).mp ⟨m,atEnd⟩
    have eq : d = ⟨x.notice,point v x⟩ := by cases d; simp_all only [Duty.mk.injEq]
    rw [u] at g
    exact ⟨⟨f,(ends_iff v f).mp a,g,eq⟩,by rw [h]⟩
  rintro ⟨⟨f,q,g,rfl⟩,rfl⟩
  have w := (completion_iff v x s.asOf (stage v x (some true) .ended) (point v x)).mpr
    ⟨f,(ends_iff v f).mpr q,rfl,rfl⟩
  exact ⟨⟨_,w.1,by rw [(arise_iff ..).mpr
    (show Required x b (stage v x (some true) .ended) ⟨x.notice,point v x⟩ from ⟨w.2,g,rfl⟩)]⟩,rfl⟩

theorem possible_iff (v x b s d) :
    (∃ y ∈ evaluate (.act v x b) s, y.duty = some d) ↔ Grounds v x b s.asOf d := by
  simp only [duty_iff]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩



theorem mail_iff (v x b s d r) :
    (∃ y ∈ evaluate (.act v x b) s, y.duty = some d ∧ y.mail = some r) ↔
      Grounds v x b s.asOf d ∧ Checked d s ∧ r = NoticeThing.report d.about s := by
  constructor
  · rintro ⟨y,m,h,a⟩
    obtain ⟨g,rfl⟩ := (duty_iff ..).mp ⟨m,h⟩
    obtain ⟨j,k,c,u⟩ := (review_iff ..).mp a
    cases Option.some.inj k
    exact ⟨g,c,u⟩
  rintro ⟨g,c,u⟩
  have p := (duty_iff v x b s _ d).mpr ⟨g,rfl⟩
  exact ⟨_,p.1,p.2,(review_iff ..).mpr ⟨d,rfl,c,u⟩⟩

theorem performed {o s r} (h : review o s = some r) (v) :
    r.finding v = .performed ↔
      ∃ l ∈ s.letters, NoticeThing.Corresponds r.duty s.asOf l ∧ NoticeThing.Prompt s.asOf l v := by
  obtain ⟨d,_,c,rfl⟩ := (review_iff ..).mp h
  have k : (NoticeThing.report d.about s).finding v = s.finding v := by cases v <;> rfl
  rw [k,NoticeThing.Mail.finding,Immediate.performed_iff,List.mem_map]
  exact ⟨fun ⟨l,m,p⟩ => ⟨l,m,c.1.2.2 l m,(NoticeThing.prompt_iff ..).mp p⟩,
    fun ⟨l,m,_,p⟩ => ⟨l,m,(NoticeThing.prompt_iff ..).mpr p⟩⟩

theorem missed {o s r} (h : review o s = some r) (v) :
    r.finding v = .missed ↔ (s.scope v).expired = .yes ∧ (s.scope v).exhaustive = .yes ∧
      ∀ l ∈ s.letters, NoticeThing.grade s.asOf l v = .no := by
  obtain ⟨d,_,_,rfl⟩ := (review_iff ..).mp h
  have k : (NoticeThing.report d.about s).finding v = s.finding v := by cases v <;> rfl
  rw [k,NoticeThing.Mail.finding,Immediate.missed_iff]
  simp



theorem sameClock (n : Notice) (s : Mail) :
    Checked ⟨n,n.time⟩ s ↔ NoticeThing.Checked n s := by
  refine ⟨And.left,fun h => ⟨h,h.1,?_⟩⟩
  intro l m
  have a := (h.2.2 l m).2.2.1
  cases n <;> exact a.2.2.2.2.1

theorem oldMail (i s) : review (original i) s = NoticeThing.review i s := by
  apply option_ext
  intro r
  rw [review_iff,NoticeThing.review_iff]
  unfold original
  constructor
  · rintro ⟨d,q,c,e⟩
    cases a : NoticeThing.duty i with
    | none => simp [a] at q
    | some n =>
      rw [a] at q
      cases Option.some.inj q
      obtain ⟨p,g⟩ := (NoticeThing.duty_iff ..).mp a
      exact ⟨n,p,g,(sameClock ..).mp c,e⟩
  rintro ⟨n,p,g,c,e⟩
  rw [(NoticeThing.duty_iff ..).mpr ⟨p,g⟩]
  exact ⟨_,rfl,(sameClock ..).mpr c,e⟩

theorem conservative (i s) :
    (evaluate (.prior i) s).map (fun y => (y.duty.map Duty.about,y.mail)) =
      [(NoticeThing.duty i,NoticeThing.review i s)] := by
  simp only [evaluate,result,List.map,oldMail]
  cases h : NoticeThing.duty i <;> simp [original,h]



theorem sameAct (x : Transfer) (s : Mail) (n : Notice) (kind : Transfer.Subject x.file.debt) :
    (∃ y ∈ evaluate (.act .delivery x .ordinary) s, y.duty = some ⟨n,x.time⟩) ↔
      x.time.through s.asOf = true ∧ NoticeThing.duty (.handover x) = some n := by
  rw [possible_iff,NoticeThing.handover_iff]
  constructor
  · rintro ⟨f,⟨a,t⟩,g,e⟩
    have p := f.proper.mpr t
    exact ⟨f.seen,⟨f.own,kind,f.same,f.history,a,p⟩,g.1,(Duty.mk.inj e).1⟩
  rintro ⟨seen,⟨a,_,q,h,g,p,r,z⟩,c,rfl⟩
  have units : x.act.what.units = x.file.debt.units := q ▸ p.2.1
  have f : Facts x s.asOf := ⟨.inl kind,a,q,h,units,r,z,p.2.2.2,seen⟩
  exact ⟨f,⟨g,f.proper.mp ⟨p,r,z⟩⟩,(atAct x).mpr c,rfl⟩

theorem sameReport (x : Transfer) (s : Mail) (r : Report) (kind : Transfer.Subject x.file.debt) :
    (∃ y ∈ evaluate (.act .delivery x .ordinary) s, y.mail = some r) ↔
    NoticeThing.review (.handover x) s = some r := by
  constructor
  · rintro ⟨y,m,a⟩
    obtain ⟨_,_,_,_,_,_,p⟩ := (graph ..).mp m
    obtain ⟨d,k,c,e⟩ := (p r).mp a
    obtain ⟨⟨_,_,_,rfl⟩,_⟩ := (duty_iff ..).mp ⟨m,k⟩
    have old := ((sameAct x s x.notice kind).mp ⟨y,m,k⟩).2
    obtain ⟨u,g⟩ := (NoticeThing.duty_iff ..).mp old
    exact (NoticeThing.review_iff ..).mpr ⟨_,u,g,c.1,e⟩
  intro h
  obtain ⟨old,c,e⟩ := NoticeThing.provenance h
  have q := ((NoticeThing.handover_iff ..).mp old).2.2
  rw [q] at old c e
  have p := (sameAct x s x.notice kind).mpr ⟨c.1,old⟩
  obtain ⟨y,m,_,a⟩ := (mail_iff .delivery x .ordinary s ⟨x.notice,x.time⟩ r).mpr
    ⟨(possible_iff ..).mp p,(sameClock ..).mpr c,e⟩
  exact ⟨y,m,a⟩



theorem lateReadings (x : Transfer) (b : Background) (s : Mail)
    (f : Facts x s.asOf) (k : Accepted.Frame x.record s.asOf)
    (yes : x.record.decision.what.finalReceipt = .yes) (own : x.record.otherGround = false)
    (late : x.record.order.due.earlier x.time = true)
    (c : Protected x b x.record.decision.time) :
    (∃ y ∈ evaluate (.act (.decision .acceptance) x b) s,
      y.duty = some ⟨x.notice,x.record.decision.time⟩) ∧
    (∀ y ∈ evaluate (.act (.decision .quotation) x b) s, y.duty = none) ∧
    (∀ y ∈ evaluate (.act .delivery x b) s, y.duty = none) := by
  have no : ¬ x.time.through x.record.order.due = true := by
    rw [Moment.before_iff] at late
    rw [Moment.through_iff]
    omega
  refine ⟨(possible_iff ..).mpr ⟨f,⟨k,by rw [yes]; rfl,own,.inr (by decide)⟩,c,rfl⟩,?_,?_⟩
  · intro y m
    cases d : y.duty with
    | none => rfl
    | some n =>
      obtain ⟨_,⟨_,_,_,a⟩,_⟩ := (possible_iff ..).mp ⟨y,m,d⟩
      exact (a.elim no (fun l => l rfl)).elim
  intro y m
  cases d : y.duty with
  | none => rfl
  | some n => exact (no ((possible_iff ..).mp ⟨y,m,d⟩).2.1.2).elim



theorem letter {v x b s y r} (m : y ∈ evaluate (.act v x b) s) (a : y.mail = some r)
    (l : Letter) (p : l ∈ s.letters) :
    l.about.transfer = some (x.file.debt,x.act) ∧
    l.about.instrument = x.cover.guaranty.id ∧ l.message.payment = x.act.uid ∧
    l.message.debt = x.file.debt.key ∧ l.message.sender = x.file.debt.debtor ∧
    l.message.recipient = x.cover.guaranty.surety ∧
    (point v x).earlier l.message.sent.time = true ∧
    (∀ z, l.message.got = some z → z.time.through s.asOf = true →
      l.message.sent.time.earlier z.time = true) ∧
    (l,NoticeThing.receipt s l) ∈ y.observed := by
  obtain ⟨_,_,_,_,_,obs,o⟩ := (graph ..).mp m
  obtain ⟨d,k,c,_⟩ := (o r).mp a
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := (duty_iff ..).mp ⟨m,k⟩
  obtain ⟨ref,seen,⟨id,debt,sender,recipient,_,got⟩,_⟩ := c.1.2.2 l p
  rw [ref,obs]
  exact ⟨rfl,rfl,id,debt,sender,recipient,c.2.2 l p,got,
    (attempts_iff ..).mpr ⟨p,seen,rfl⟩⟩

theorem tooEarly {v x b s y} (m : y ∈ evaluate (.act v x b) s) (l : Letter)
    (p : l ∈ s.letters) (early : l.message.sent.time.through (point v x) = true) :
    y.mail = none := by
  cases a : y.mail with
  | none => rfl
  | some r =>
    obtain ⟨_,_,_,_,_,_,after,_⟩ := letter m a l p
    rw [Moment.before_iff] at after
    rw [Moment.through_iff] at early
    omega




theorem firstEnd {v x b s y d} (m : y ∈ evaluate (.act v x b) s) (h : y.duty = some d)
    (t : Moment) :
    Accepted.State.ended ∈ Accepted.Completion.read v x.record t ↔ d.since.through t = true := by
  obtain ⟨⟨f,a,_,rfl⟩,_⟩ := (duty_iff ..).mp ⟨m,h⟩
  have e := (ends_iff v f).mpr a
  cases v with
  | delivery =>
    obtain ⟨g,_,p⟩ := (Accepted.Completion.direct ..).mp e
    rw [Accepted.Completion.direct,and_iff_right g,and_iff_left p]
    rfl
  | decision r =>
    obtain ⟨frame,k⟩ := (Accepted.Completion.confirmed ..).mp e
    rw [Accepted.Completion.confirmed,and_iff_left k]
    obtain ⟨i,j,l,n,o,p,q,u,w,_,z⟩ := frame
    exact ⟨fun g => g.2.2.2.2.2.2.2.2.2.1,fun g => ⟨i,j,l,n,o,p,q,u,w,g,z⟩⟩



def certainty (v : Scope) (x : Transfer) (b : Background) (s : Mail) :=
  Evidence.conclude (evaluate (.act v x b) s) (fun y => y.duty.isSome)

theorem certain_iff (r x b s) :
    certainty (.decision r) x b s = .yes ↔
      Grounds (.decision r) x b s.asOf ⟨x.notice,x.record.decision.time⟩ ∧
      x.record.decision.what.finalReceipt = .yes := by
  rw [certainty,Evidence.certain_iff]
  constructor
  · rintro ⟨⟨y,m⟩,all⟩
    obtain ⟨d,k⟩ := Option.isSome_iff_exists.mp (all y m)
    obtain ⟨f,a,p,rfl⟩ := (possible_iff ..).mp ⟨y,m,k⟩
    refine ⟨⟨f,a,p,rfl⟩,?_⟩
    obtain ⟨frame,allowed,_⟩ := a
    have absent : x.record.decision.what.finalReceipt.allows false ≠ true := by
      intro legal
      let z := Accepted.consequence r x.record false
      have zmem : z ∈ Accepted.answers r x.record s.asOf := by
        rw [Accepted.answers,if_pos ((Accepted.entered_iff ..).mpr frame)]
        exact List.mem_map.mpr ⟨false,(Evidence.option_iff ..).mpr legal,rfl⟩
      let e := stage (.decision r) x (some false) z.original
      have emem : e ∈ stages (.decision r) x s.asOf :=
        (stages_iff ..).mpr ⟨f,_,_,Or.inr ⟨z,(Accepted.answer_iff ..).mp zmem,rfl,rfl⟩,rfl⟩
      have row : result (some e) (status x b) (arise x b e) s ∈
          evaluate (.act (.decision r) x b) s := List.mem_map.mpr ⟨e,emem,rfl⟩
      obtain ⟨j,eq⟩ := Option.isSome_iff_exists.mp (all _ row)
      have endAt := ((arise_iff ..).mp eq).1
      have bad := ((completion_iff ..).mp ⟨emem,endAt⟩).2.2.2
      have clash : (some false : Option Bool) = some true := congrArg Stage.choice bad
      contradiction
    cases h : x.record.decision.what.finalReceipt <;> simp [h,Evidence.allows] at allowed absent ⊢
  rintro ⟨g,yes⟩
  obtain ⟨y,m,h⟩ := (possible_iff ..).mpr g
  refine ⟨⟨y,m⟩,?_⟩
  have frame : Accepted.Frame x.record s.asOf := g.2.1.1
  have seen : x.record.decision.time.through s.asOf = true := frame.2.2.2.2.2.2.2.2.2.1
  intro z a
  have eq : z = y := by
    simp only [evaluate,stages,if_pos ((recorded_iff ..).mpr g.1),if_pos seen,
      Accepted.answers,if_pos ((Accepted.entered_iff ..).mpr frame),yes,
      show Evidence.yes.options = [true] from rfl,List.map,List.mem_cons,List.not_mem_nil,
      or_false] at a m
    exact a.trans m.symm
  rw [eq,h]
  rfl

end Dogma.Repeat.NoticeService
