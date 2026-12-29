import Dogma.MembersCommon
import Dogma.OffsetCoordinates





set_option autoImplicit false
namespace Dogma.PartnerDeal
open Secondary Secondary.Means.Instant Secondary.Means.Instant.Presentation.Members
open Offset.Register.Audit
open Secondary.Capital (Entry)

structure Title where
  claim : Offset.Claim
  birth : Moment
  right : Evidence
  deriving DecidableEq, Repr

abbrev Title.b (a : Title) := a.claim.b

structure Cover where
  link : Relation
  untilTime : Option Moment := none
  deriving DecidableEq, Repr

structure Book where
  company : Person
  members : List Person
  debts : List Title
  grounds : List Cover
  letters : List History
  tape : List Entry
  marks : List Receipts.Attribution
  full : Evidence

structure Text where
  key : Key
  first : Key
  body : Dogma.Demand
  deriving DecidableEq, Repr

abbrev Writ := Item Text

def address (d : Writ) : Catalog.Name := (d.deal,d.what.key)


def fromCash (d : Presentation.Demand) : Writ :=
  ⟨d.uid,d.deal,d.time,⟨d.what.debt,d.what.principalCall,
    ⟨d.what.sender,d.what.against,.doAct,.money d.what.currency,d.what.amount⟩⟩⟩

def unique {α : Type} : List α → Option α
  | [x] => some x
  | _ => none

theorem one {α : Type} (xs : List α) (x : α) : unique xs=some x ↔ xs=[x] := by
  cases xs with
  | nil => simp [unique]
  | cons y ys => cases ys <;> simp [unique]

def titles (b : Book) (k : Catalog.Name) :=
  b.debts.filter fun a => Catalog.id a.b == k

def grounds (b : Book) (d : Writ) :=
  b.grounds.filter fun g => Catalog.id g.link.debt == address d &&
    g.link.additional == d.what.body.against && g.link.opened.through d.time &&
    g.untilTime.all (fun t => d.time.earlier t)

def firstLetters (b : Book) (d : Writ) :=
  b.letters.filter fun h => h.request.uid == d.what.first && h.request.time.earlier d.time

def visible (b : Book) (t : Moment) :=
  b.tape.filter fun e => e.time.through t

def numbers (b : Book) (d : Writ) :=
  d.uid :: ((visible b d.time).map Item.uid ++
    (b.letters.filter fun h => h.request.time.through d.time).bind fun h =>
      h.request.uid :: EventKeys.opt (visibleHistory h d.time).answer)

def rows (b : Book) (a : Title) (t : Moment) :=
  (visible b t).filter fun e => (e.deal,e.what.forKey) == Catalog.id a.b

theorem entered (b a t e) : e ∈ rows b a t ↔
    e ∈ b.tape ∧ e.time.through t=true ∧ e.deal=a.b.deal ∧ e.what.forKey=a.b.key := by
  simp [rows,visible,List.mem_filter,Catalog.id,and_assoc]

theorem noMix {b : Book} {a z : Title} {e : Entry} {t u : Moment}
    (x : e ∈ rows b a t) (y : e ∈ rows b z u) : Catalog.id a.b=Catalog.id z.b := by
  exact ((beq_iff_eq ..).mp (List.mem_filter.mp x).2).symm.trans
    ((beq_iff_eq ..).mp (List.mem_filter.mp y).2)

theorem otherDebt (b : Book) (a : Title) (t : Moment) (e : Entry)
    (ne : e.deal≠a.b.deal ∨ e.what.forKey≠a.b.key) :
    rows {b with tape:=e::b.tape} a t=rows b a t := by
  simp only [rows,visible,List.filter_cons]
  split
  · simp [List.filter_cons,Catalog.id,show ¬(e.deal=a.b.deal ∧ e.what.forKey=a.b.key) from
      fun h => ne.elim (· h.1) (· h.2)]
  · rfl



def checked (b : Book) (a : Title) (t : Moment) (e : Entry) :=
  e.what.recipient == a.b.creditor && e.what.object == a.b.object &&
    decide (0 < e.what.units) && a.birth.through e.time && e.time.earlier t &&
    (e.what.giver == a.b.debtor ||
      (a.b.debtor == b.company && decide (e.what.giver ∈ b.members) &&
       e.what.giver != a.b.creditor)) &&
    ((e.what.giver == a.b.debtor && !(b.marks.any (Receipts.relevant e t))) ||
      Receipts.applies b.marks e t)

def Posted (b : Book) (a : Title) (t : Moment) (e : Entry) :=
  e.what.recipient=a.b.creditor ∧ e.what.object=a.b.object ∧
  0 < e.what.units ∧ a.birth.through e.time=true ∧ e.time.earlier t=true ∧
  (e.what.giver=a.b.debtor ∨
    (a.b.debtor=b.company ∧ e.what.giver ∈ b.members ∧ e.what.giver≠a.b.creditor)) ∧
  ((e.what.giver=a.b.debtor ∧ ¬∃ m ∈ b.marks, Receipts.relevant e t m=true) ∨
    ((∃ m ∈ b.marks, Receipts.relevant e t m=true) ∧
      ∀ m ∈ b.marks, Receipts.relevant e t m=true →
        m.item=e ∧ e.time.through m.atTime=true ∧ m.toward=.yes))

theorem posting (b a t e) : checked b a t e=true ↔ Posted b a t e := by
  have neg : b.marks.any (Receipts.relevant e t)=false ↔ ¬∃ m ∈ b.marks, Receipts.relevant e t m=true := by
    rw [←List.any_eq_true]; cases b.marks.any (Receipts.relevant e t) <;> decide
  simp [checked,Posted,Receipts.purpose,neg,and_assoc]

def paid (b : Book) (a : Title) (t : Moment) := Receipts.total (rows b a t)
def account (b : Book) (a : Title) (t : Moment) := settle a.b.units (paid b a t)
def sheet (b : Book) (a : Title) (t : Moment) := Receipts.distribute a.b.units (rows b a t)

theorem balance (b a t) :
    (sheet b a t).map Receipts.Row.item=rows b a t ∧
    Receipts.sum (sheet b a t)=(account b a t).credited ∧
    Balances a.b.units (paid b a t) (account b a t) :=
  ⟨Receipts.record ..,Receipts.credited ..,(settle_iff ..).mp rfl⟩




theorem unchanged (b : Book) (a : Title) (t : Moment) (l block r : List Entry)
    (skip : ∀ e ∈ block, e.deal≠a.b.deal ∨ e.what.forKey≠a.b.key ∨
      e.time.through t=false) :
    let after := {b with tape:=l ++ block ++ r}
    let before := {b with tape:=l ++ r}
    rows after a t=rows before a t ∧ sheet after a t=sheet before a t ∧
      account after a t=account before a t := by
  have off : rows {b with tape:=block} a t=[] := by
    cases h : rows {b with tape:=block} a t with
    | nil => rfl
    | cons e es =>
      have m : e ∈ rows {b with tape:=block} a t := by rw [h];simp
      obtain ⟨p,w,g,k⟩ := (entered ..).mp m
      rcases skip e p with x|x|x
      · exact (x g).elim
      · exact (x k).elim
      · rw [x] at w; contradiction
  have eq : rows {b with tape:=l ++ block ++ r} a t=rows {b with tape:=l ++ r} a t := by
    have app (f : Entry → Bool) (xs ys : List Entry) :
        (xs ++ ys).filter f=xs.filter f ++ ys.filter f := by
      induction xs with
      | nil => rfl
      | cons e es ih =>
        simp only [List.cons_append,List.filter_cons,ih]
        split <;> rfl
    unfold rows visible at off ⊢
    simp only [app,off,List.append_nil]
  exact ⟨eq,by unfold sheet;rw [eq],by unfold account paid;rw [eq]⟩

structure Case where
  a : Title
  g : Cover
  h : History
  due : Moment

def seen (x : Case) (d : Writ) := visibleHistory x.h d.time
def opening (b : Book) (x : Case) (d : Writ) :=
  x.a.b.units - Receipts.total ((rows b x.a d.time).filter fun e =>
    e.time.earlier x.h.request.time)
def window (x : Case) (d : Writ) := schedule .receipt (seen x d) d.time

def apart (x : Case) (d : Writ) (e : Entry) :=
  e.time != x.h.request.time && (seen x d).answer.all fun r =>
    e.time != r.time && some e.time != r.what.received

def separate (d : Writ) (r : Answer) :=
  r.time != d.time && r.what.received != some d.time



def aligned (b : Book) (t : Moment) :=
  (b.marks.filter (fun m => m.atTime.through t)).all
    (fun m => decide (m.item ∈ visible b t))

theorem alignment (b t) : aligned b t=true ↔
    ∀ m ∈ b.marks, m.atTime.through t=true → m.item ∈ visible b t := by
  simp [aligned,List.all_eq_true,List.mem_filter]

def fits (b : Book) (d : Writ) (x : Case) :=
  let q := d.what.body
  let h := seen x d
  b.full == .yes && aligned b d.time && x.a.right == .yes && x.a.b.debtor == b.company &&
    x.g.link.debt == x.a.b && decide (q.against ∈ b.members) &&
    (x.g.link.basis == .statute || x.g.link.basis == .contract) &&
    x.a.birth.through x.due && x.g.link.opened.through x.h.request.time &&
    q.byWhom == x.a.b.creditor && q.conduct == .doAct && x.a.b.conduct == .doAct &&
    q.object == x.a.b.object && decide (0 < q.quantity) &&
    h.request.what.deadline.isSome && h.answer.all (separate d) &&
    Secondary.applies .citation x.g.link x.due d.time h &&
    decide (x.h.request.what.amount ≤ opening b x d) &&
    EventKeys.distinct (numbers b d) && Trace.ordered (visible b d.time) &&
    (rows b x.a d.time).all (fun e => checked b x.a d.time e && apart x d e)

def fixed : Offset.Term → Option Moment
  | .on t => some t
  | _ => none

def select (b : Book) (d : Writ) : Option Case := do
  let a ← unique (titles b (address d))
  let g ← unique (grounds b d)
  let h ← unique (firstLetters b d)
  let u ← fixed a.claim.term
  let x : Case := ⟨a,g,h,u⟩
  if fits b d x then some x else none

def Facts (b : Book) (d : Writ) (x : Case) :=
  let q := d.what.body
  let h := seen x d
  (b.full=.yes ∧ (∀ m ∈ b.marks, m.atTime.through d.time=true → m.item ∈ visible b d.time)) ∧
  x.a.right=.yes ∧ x.a.b.debtor=b.company ∧
  x.g.link.debt=x.a.b ∧ q.against ∈ b.members ∧
  (x.g.link.basis=.statute ∨ x.g.link.basis=.contract) ∧
  x.a.birth.through x.due=true ∧ x.g.link.opened.through x.h.request.time=true ∧
  q.byWhom=x.a.b.creditor ∧ q.conduct=.doAct ∧ x.a.b.conduct=.doAct ∧
  q.object=x.a.b.object ∧ 0 < q.quantity ∧
  (∃ t, h.request.what.deadline=some t) ∧ (∀ r, h.answer=some r → separate d r=true) ∧
  Established .citation x.g.link d.time ∧ addressed x.g.link x.due d.time h.request=true ∧
  (∀ r, h.answer=some r → valid h.request r=true) ∧
  x.h.request.what.amount ≤ opening b x d ∧
  EventKeys.Unique (numbers b d) ∧ Trace.Admissible (visible b d.time) ∧
  ∀ e ∈ rows b x.a d.time, Posted b x.a d.time e ∧ apart x d e=true

def Bound (b : Book) (d : Writ) (x : Case) :=
  titles b (address d)=[x.a] ∧ grounds b d=[x.g] ∧ firstLetters b d=[x.h] ∧
  x.a.claim.term=.on x.due ∧ Facts b d x

theorem tested (b d x) : fits b d x=true ↔ Facts b d x := by
  have all (r : Option Answer) (f : Answer → Bool) :
      r.all f=true ↔ ∀ y, r=some y → f y=true := by cases r <;> simp [Option.all]
  have someDate (o : Option Moment) : o.isSome=true ↔ ∃ t, o=some t := by cases o <;> simp
  simp [fits,Facts,alignment,Secondary.applies,all,someDate,source_iff,EventKeys.distinct_iff,
    Trace.ordered_iff,List.all_eq_true,posting,and_assoc]

theorem selected (b d x) : select b d=some x ↔ Bound b d x := by
  have fixDate (q t) : fixed q=some t ↔ q=.on t := by cases q <;> simp [fixed]
  have guardCase (y : Case) :
      (if fits b d y then some y else none)=some x ↔ y=x ∧ Facts b d y := by
    cases k : fits b d y <;> simp [←tested,k]
  simp only [select,bind,Option.bind_eq_some,one,fixDate,guardCase]
  constructor
  · rintro ⟨a,s,g,p,h,l,u,m,rfl,f⟩
    exact ⟨s,p,l,m,f⟩
  · rintro ⟨s,p,l,m,f⟩
    exact ⟨_,s,_,p,_,l,_,m,rfl,f⟩

theorem identity {b d x} (v : Bound b d x) :
    x.a ∈ b.debts ∧ x.a.b.deal=d.deal ∧ x.a.b.key=d.what.key ∧
    x.g ∈ b.grounds ∧ x.g.link.debt=x.a.b ∧ x.g.link.additional=d.what.body.against ∧
    (∀ t, x.g.untilTime=some t → d.time.earlier t=true) ∧
    x.h ∈ b.letters ∧ x.h.request.uid=d.what.first ∧
    x.h.request.deal=d.deal ∧ x.h.request.what.key=d.what.key ∧
    x.h.request.what.creditor=d.what.body.byWhom ∧ x.h.request.what.debtor=b.company ∧
    x.due.through x.h.request.time=true ∧ x.h.request.time.earlier d.time=true := by
  obtain ⟨a,g,h,_,f⟩ := v
  have am : x.a ∈ titles b (address d) := by rw [a]; simp
  have gm : x.g ∈ grounds b d := by rw [g]; simp
  have hm : x.h ∈ firstLetters b d := by rw [h]; simp
  have opt (o : Option Moment) :
      o.all d.time.earlier=true ↔ ∀ u, o=some u → d.time.earlier u=true := by
    cases o <;> simp [Option.all]
  simp [titles,List.mem_filter,Catalog.id,address,and_assoc] at am
  simp [grounds,List.mem_filter,opt,and_assoc] at gm
  simp [firstLetters,List.mem_filter] at hm
  obtain ⟨_,_,co,eq,_,_,_,_,wh,_,_,_,_,_,_,_,first,_⟩ := f
  obtain ⟨de,k,c,p,_,_,m,t,_⟩ := (addressed_iff ..).mp first
  rw [eq] at de k c p
  exact ⟨am.1,am.2.1,am.2.2,gm.1,eq,gm.2.2.1,gm.2.2.2.2,hm.1,hm.2.1,
    de.trans am.2.1,k.trans am.2.2,c.symm.trans wh.symm,p.symm.trans co,m,t⟩

theorem once {b d x e f} (v : Bound b d x) (he : e ∈ rows b x.a d.time)
    (hf : f ∈ visible b d.time) (h : e.uid=f.uid) : e=f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ord,_⟩ := v.2.2.2.2
  exact Trace.unique_id ord (List.mem_filter.mp he).1 hf h

theorem marksAgree {b d x m e} (v : Bound b d x) (a : m ∈ b.marks)
    (t : m.atTime.through d.time=true) (p : e ∈ visible b d.time) (id : e.uid=m.item.uid) :
    e=m.item := by
  have atCut := v.2.2.2.2.1.2 m a t
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ord,_⟩ := v.2.2.2.2
  exact Trace.unique_id ord p atCut id

theorem sameAccount {b d x d' y} (v : Bound b d x) (w : Bound b d' y)
    (k : address d=address d') (t : d.time=d'.time) :
    x.a=y.a ∧ account b x.a d.time=account b y.a d'.time ∧
      sheet b x.a d.time=sheet b y.a d'.time := by
  have h := v.1
  rw [k,w.1] at h
  have e : x.a=y.a := (List.cons.inj h).1.symm
  rw [e,t]
  exact ⟨rfl,rfl,rfl⟩

theorem sizes {b d x} (v : Bound b d x) :
    0 < d.what.body.quantity ∧ window x d ≤ x.h.request.what.amount ∧
    x.h.request.what.amount ≤ opening b x d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pos,_,_,_,_,reply,le,_⟩ := v.2.2.2.2
  refine ⟨pos,?_,le⟩
  unfold window schedule
  split
  · exact Nat.le_refl _
  unfold denied
  cases h : (seen x d).answer with
  | none => exact Nat.zero_le _
  | some r =>
    have lim := ((valid_iff ..).mp (reply r h)).2.2.2.2.2.1
    change (if _ then r.what.refused else 0) ≤ _
    split
    · exact lim
    · exact Nat.zero_le _

def Trigger (x : Case) (d : Writ) (n : Nat) :=
  let h := seen x d
  (∃ t, h.request.what.deadline=some t ∧ t.earlier d.time=true ∧
    ¬∃ r u, h.answer=some r ∧ r.what.received=some u ∧ u.through t=true) ∨
  (∃ r u, h.answer=some r ∧ r.what.received=some u ∧ u.earlier d.time=true ∧
    n ≤ r.what.refused)

theorem sequence {b d x} (v : Bound b d x) :
    d.what.body.quantity ≤ window x d ↔
    d.what.body.quantity ≤ x.h.request.what.amount ∧ Trigger x d d.what.body.quantity := by
  have s := sizes v
  have f (m : d.what.body.quantity ≤ x.h.request.what.amount) :
      d.what.body.quantity ≤ window x d ↔ Trigger x d d.what.body.quantity :=
    schedule_iff .receipt (seen x d) d.time _ m s.1
  exact ⟨fun h => let m := Nat.le_trans h s.2.1; ⟨m,(f m).mp h⟩,
    fun h => (f h.1).mpr h.2⟩



theorem members (b : Book) (a : Title) (d : Presentation.Demand) (c : Company)
    (tape : b.tape=c.tape) (debt : a.b=Receipts.principal c) :
    rows b a d.time=Receipts.rows c d ∧
    sheet b a d.time=Receipts.sheet c d ∧ account b a d.time=Receipts.current c d := by
  have k : rows b a d.time=Receipts.rows c d := by
    unfold rows visible Receipts.rows Presentation.Members.seen
    rw [tape,debt]
    have pair (e : Entry) : ((e.deal,e.what.forKey) == Catalog.id (Receipts.principal c)) =
        sameDebt c e := by
      rw [Bool.eq_iff_iff]
      simp [Catalog.id,sameDebt,Receipts.principal]
    exact congrArg (fun f => List.filter f (Presentation.Members.seen c d)) (funext pair)
  exact ⟨k,by rw [sheet,k,debt];rfl,by rw [account,paid,k,debt];rfl⟩

end Dogma.PartnerDeal
