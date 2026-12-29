import Dogma.NoticeThing




set_option autoImplicit false
namespace Dogma.Repeat.NoticeThing
open Immediate



structure Reference where
  creditor : Person
  instrument : Key
  transfer : Option (Bond × Item Delivery)
  deriving Repr, DecidableEq

def Notice.reference : Notice → Reference
  | .cash _ k u => ⟨k,u.id,none⟩
  | .goods b a _ i => ⟨b.creditor,i,some (b,a)⟩

def Notice.time : Notice → Moment
  | .cash d .. => atEvent d.paid
  | .goods _ a .. => a.time

structure Letter where
  about : Reference
  message : Message


  undated : Option Evidence := none
  deriving Repr, DecidableEq

structure Mail where
  asOf : Moment
  sent : Scope
  delivered : Scope
  letters : List Letter
  deriving Repr, DecidableEq

def addressed (d : Notice) (t : Moment) (m : Message) :=
  match d with
  | .cash r .. => concerns r t m
  | .goods b a p _ =>
    m.payment == a.uid && m.debt == b.key && m.sender == b.debtor && m.recipient == p &&
    a.time.earlier m.sent.time && (arrival t m).all fun (r : Stamp) => m.sent.time.earlier r.time

def RelatedTo (d : Notice) (t : Moment) (m : Message) :=
  match d with
  | .cash r .. => Related r t m
  | .goods b a p _ =>
    m.payment = a.uid ∧ m.debt = b.key ∧ m.sender = b.debtor ∧ m.recipient = p ∧
    a.time.earlier m.sent.time = true ∧
    ∀ r, m.got = some r → r.time.through t = true → m.sent.time.earlier r.time = true

theorem addressed_iff (d t m) : addressed d t m = true ↔ RelatedTo d t m := by
  cases d with
  | cash => exact concerns_iff ..
  | goods =>
    cases h : m.got with
    | none => simp [addressed,RelatedTo,arrival,h,Option.all,and_assoc]
    | some r =>
      cases e : r.time.through t <;>
        simp [addressed,RelatedTo,arrival,h,e,Option.all,and_assoc]

def checkLetter (d : Notice) (t : Moment) (l : Letter) :=
  l.about == d.reference && visible t l.message && addressed d t l.message &&
  (!l.undated.isSome || (l.message.got.isNone && l.message.sent.time.earlier t))

def Corresponds (d : Notice) (t : Moment) (l : Letter) :=
  l.about = d.reference ∧ l.message.sent.time.through t = true ∧ RelatedTo d t l.message ∧
  (∀ e, l.undated = some e → l.message.got = none ∧
    ∃ u, l.message.sent.time.earlier u = true ∧ u.through t = true)

theorem letter_iff (d t l) : checkLetter d t l = true ↔ Corresponds d t l := by
  have room : l.message.sent.time.earlier t = true ↔
      ∃ u, l.message.sent.time.earlier u = true ∧ u.through t = true := by
    refine ⟨fun h => ⟨t,h,by simp [Moment.through]⟩,?_⟩
    rintro ⟨u,a,b⟩
    simp only [Moment.before_iff,Moment.through_iff] at *
    omega
  cases g : l.undated <;> cases e : l.message.got <;>
    simp [checkLetter,Corresponds,visible,addressed_iff,g,e,room,and_assoc]

def valid (d : Notice) (s : Mail) :=
  d.time.through s.asOf && apart (s.letters.map Letter.message) &&
    s.letters.all (checkLetter d s.asOf)

def Checked (d : Notice) (s : Mail) :=
  d.time.through s.asOf = true ∧ apart (s.letters.map Letter.message) = true ∧
    ∀ l ∈ s.letters, Corresponds d s.asOf l

theorem valid_iff (d s) : valid d s = true ↔ Checked d s := by
  simp [valid,Checked,List.all_eq_true,letter_iff,and_assoc]



inductive Receipt where
  | gap | absent | undated (grade : Evidence) | dated (stamp : Stamp)
  deriving Repr, DecidableEq

def receipt (s : Mail) (l : Letter) : Receipt :=
  match l.undated with
  | some e => Receipt.undated e
  | none => match arrival s.asOf l.message with
    | some r => .dated r
    | none => if s.delivered.exhaustive = .yes then .absent else .gap

def grade (t : Moment) (l : Letter) (v : Trigger) :=
  match v, l.undated with
  | .delivery, some e => e
  | _, _ => timely t l.message v

def Mail.scope (s : Mail) : Trigger → Scope
  | .dispatch => s.sent
  | .delivery => s.delivered

def Mail.finding (s : Mail) (v : Trigger) :=
  decideAt (s.scope v) (s.letters.map fun l => grade s.asOf l v)

structure Report where
  duty : Notice
  mail : List (Letter × Receipt)
  sent : Finding
  delivered : Finding
  deriving Repr, DecidableEq

def report (d : Notice) (s : Mail) : Report :=
  ⟨d,s.letters.map (fun l => (l,receipt s l)),s.finding .dispatch,s.finding .delivery⟩



def review (i : Input) (s : Mail) : Option Report := do
  let d ← duty i
  if valid d s then some (report d s) else none

theorem review_iff (i s r) : review i s = some r ↔
    ∃ d, OwnPerformance i d ∧ SecuredBefore i d ∧ Checked d s ∧ r = report d s := by
  simp only [review,bind,Option.bind_eq_some,←and_assoc,←duty_iff]
  constructor
  · rintro ⟨d,h,p⟩
    split at p
    · rename_i k
      exact ⟨d,⟨h,(valid_iff ..).mp k⟩,(Option.some.inj p).symm⟩
    contradiction
  rintro ⟨d,⟨h,k⟩,rfl⟩
  exact ⟨d,h,if_pos ((valid_iff ..).mpr k)⟩

def Report.finding (r : Report) : Trigger → Finding
  | .dispatch => r.sent
  | .delivery => r.delivered

theorem provenance {i s r} (h : review i s = some r) :
    duty i = some r.duty ∧ Checked r.duty s ∧ r = report r.duty s := by
  obtain ⟨d,u,v,c,rfl⟩ := (review_iff ..).mp h
  exact ⟨(duty_iff ..).mpr ⟨u,v⟩,c,rfl⟩

theorem preserved {i s r} (h : review i s = some r) (l q) :
    (l,q) ∈ r.mail ↔ l ∈ s.letters ∧ Corresponds r.duty s.asOf l ∧ q = receipt s l := by
  obtain ⟨_,c,e⟩ := provenance h
  have eq := congrArg Report.mail e
  rw [eq]
  simp only [report,List.mem_map,Prod.mk.injEq,exists_eq_right_right]
  constructor
  · rintro ⟨a,g,rfl,rfl⟩
    exact ⟨g,c.2.2 a g,rfl⟩
  rintro ⟨m,_,rfl⟩
  exact ⟨l,m,rfl,rfl⟩

def Prompt (t : Moment) (l : Letter) (v : Trigger) :=
  match v with
  | .dispatch => l.message.sent.prompt = Evidence.yes
  | .delivery => l.undated = some Evidence.yes ∨
    (l.undated = none ∧ ∃ u, arrival t l.message = some u ∧ u.prompt = Evidence.yes)

theorem prompt_iff (t l v) : grade t l v = .yes ↔ Prompt t l v := by
  cases v <;> cases e : l.undated <;> simp [grade,Prompt,found,act,e]

theorem performed {i s r} (h : review i s = some r) (v) :
    r.finding v = .performed ↔
      ∃ l ∈ s.letters, Corresponds r.duty s.asOf l ∧ Prompt s.asOf l v := by
  obtain ⟨_,c,e⟩ := provenance h
  have k : r.finding v = s.finding v := by rw [e]; cases v <;> rfl
  rw [k,Mail.finding,performed_iff,List.mem_map]
  exact ⟨fun ⟨l,m,p⟩ => ⟨l,m,c.2.2 l m,(prompt_iff ..).mp p⟩,
    fun ⟨l,m,_,p⟩ => ⟨l,m,(prompt_iff ..).mpr p⟩⟩

theorem missed {i s r} (h : review i s = some r) (v) :
    r.finding v = .missed ↔ (s.scope v).expired = .yes ∧ (s.scope v).exhaustive = .yes ∧
      ∀ l ∈ s.letters, grade s.asOf l v = .no := by
  have e := (provenance h).2.2
  have k : r.finding v = s.finding v := by rw [e]; cases v <;> rfl
  rw [k,Mail.finding,missed_iff]
  simp

theorem undated {i s r} (h : review i s = some r) (l : Letter)
    (m : l ∈ s.letters) (u : l.undated = some .unknown) :
    (l,.undated .unknown) ∈ r.mail ∧ l.message.got = none ∧
    r.delivered ≠ .missed ∧
    (r.delivered = .performed → ∃ a ∈ s.letters, a ≠ l ∧ Prompt s.asOf a .delivery) := by
  have c := (provenance h).2.1.2.2 l m
  refine ⟨(preserved h ..).mpr ⟨m,c,by simp [receipt,u]⟩,(c.2.2.2 _ u).1,?_,?_⟩
  · intro no
    have g := ((missed h .delivery).mp no).2.2 l m
    simp [grade,u] at g
  intro yes
  obtain ⟨a,b,_,p⟩ := (performed h .delivery).mp yes
  refine ⟨a,b,?_,p⟩
  rintro rfl
  simp [Prompt,u] at p



def ofPacket (a : Reference) (s : Packet) : Mail :=
  ⟨s.asOf,s.sent,s.delivered,(known s.asOf s.mail).map fun m => ⟨a,m,none⟩⟩

theorem sameFinding (a s v) : (ofPacket a s).finding v = s.outcome v := by
  cases v <;> simp [Mail.finding,Mail.scope,ofPacket,Packet.outcome,Packet.scope,
    grades,List.map_map,Function.comp_def,grade]

theorem sameCheck (d k u s) :
    let q := Notice.cash d k u
    Checked q (ofPacket q.reference s) ↔
      (atEvent d.paid).through s.asOf = true ∧ apart (known s.asOf s.mail) = true ∧
      ∀ m ∈ s.mail, recorded s.asOf m = true → visible s.asOf m = true ∧ Related d s.asOf m := by
  simp [Checked,ofPacket,Notice.time,Corresponds,RelatedTo,visible,List.map_map,
    Function.comp_def,known,List.mem_filter]
  intro _ _
  constructor
  · intro h m a b
    have g := h _ m a b rfl
    exact ⟨g.2.1,g.2.2.1⟩
  intro h l m a b e
  subst l
  exact ⟨rfl,(h m a b).1,(h m a b).2,by simp⟩

open Revision



theorem priorMail_iff (i n s r) : Immediate.inspect i n s = some r ↔
    ∃ z k u v,
      Integrated.evaluate i Integrated.strict = .ok z ∧
      r.duty.paid.id = n ∧ s.asOf.day ≤ i.input.story.raw.asOf ∧
      (∀ e ∈ i.input.story.raw.events, (atEvent e).through s.asOf = true) ∧
      review (.money z n) (ofPacket (Notice.cash r.duty k u).reference s) = some v ∧
      v.duty = .cash r.duty k u ∧ v.sent = r.sent ∧ v.delivered = r.received := by
  rw [Immediate.checked]
  constructor
  · rintro ⟨z,d,h,p,a,⟨id,now,day,all,apart,rel⟩,rfl⟩
    obtain ⟨k,u,b⟩ := (money_both z n d).mpr a
    let q := Notice.cash d k u
    let t := ofPacket q.reference s
    have valid : Checked q t := (sameCheck ..).mpr ⟨now,apart,rel⟩
    obtain ⟨l,g⟩ := (duty_iff ..).mp b
    exact ⟨z,k,u,report q t,Integrated.graph.mpr ⟨h,p⟩,id,day,all,
      (review_iff ..).mpr ⟨q,l,g,valid,rfl⟩,rfl,sameFinding ..,sameFinding ..⟩
  rintro ⟨z,k,u,v,e,id,day,all,j,b,f,g⟩
  obtain ⟨l,c,o⟩ := provenance j
  rw [b] at l c
  obtain ⟨now,apart,rel⟩ := (sameCheck ..).mp c
  have h := (money_both ..).mp ⟨k,u,l⟩
  refine ⟨z,r.duty,(Integrated.graph.mp e).1,(Integrated.graph.mp e).2,h,
    ⟨id,now,day,all,apart,rel⟩,?_⟩
  have a := f.symm.trans (congrArg Report.sent o)
  have w := g.symm.trans (congrArg Report.delivered o)
  have sent : r.sent = s.outcome .dispatch := a.trans (sameFinding ..)
  have got : r.received = s.outcome .delivery := w.trans (sameFinding ..)
  cases r with
  | mk old sentOld gotOld =>
    change sentOld = s.outcome .dispatch at sent
    change gotOld = s.outcome .delivery at got
    rw [sent,got]
    rfl

end Dogma.Repeat.NoticeThing
