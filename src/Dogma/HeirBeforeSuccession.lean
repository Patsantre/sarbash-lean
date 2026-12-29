import Dogma.HeirBeforeBook




set_option autoImplicit false
namespace Dogma.Personal.Transfer.Heirs.HeirBefore
open Promise HeirPortion
open Inheritance.File.Principal (inherited_iff Basis heirDebt unpaid)



structure Survey where
  row : Row
  total : Nat
  complete : Evidence
  asOf : Moment
  seen : Moment

def event (s : Ticket) := s.a.h.notice.event
def lender (s : Ticket) := s.a.h.main.source.debt.creditor
def payer (s : Ticket) := s.a.h.cover.guaranty.surety

def related (s : Ticket) (h : History.Input) :=
  h.main.source.born.earlier (event s).happened && h.cover.signed.earlier (event s).happened &&
  h.main.source.debt.debtor == (event s).who && h.main.source.debt.creditor == lender s &&
  h.cover.guaranty.surety == payer s

def Related (s : Ticket) (h : History.Input) :=
  h.main.source.born.earlier (event s).happened = true ∧
  h.cover.signed.earlier (event s).happened = true ∧
  h.main.source.debt.debtor = (event s).who ∧ h.main.source.debt.creditor = lender s ∧
  h.cover.guaranty.surety = payer s

theorem related_iff (s h) : related s h = true ↔ Related s h := by
  simp [related,Related,and_assoc]

def certified (s : Ticket) (r : Survey) :=
  let h := s.a.h
  let d := event s
  let g := r.row.grant
  s.time.through r.asOf && h.notice.proof == ⟨.yes,.no,.no⟩ &&
  d.happened.through h.notice.learned && h.notice.learned.through r.seen &&
  related s h && h.second.all (fun b => related s (other s.a b)) &&
  s.shape.debtor == ⟨false,false⟩ &&
  (s.pay :: History.cash h).all (fun e => e.time != d.happened) &&
  Mortal.accepts d g r.asOf r.seen && g.heir != lender s && g.heir != payer s &&
  r.complete == .yes && EventKeys.distinct (keys [r.row]) &&
  Portfolio.total (r.row.assets.map Asset.value) == g.value && g.value == r.total

structure Certified (s : Ticket) (r : Survey) : Prop where
  observed : s.time.through r.asOf = true
  proof : s.a.h.notice.proof = ⟨.yes,.no,.no⟩
  reported : (event s).happened.through s.a.h.notice.learned = true
  seen : s.a.h.notice.learned.through r.seen = true
  main : Related s s.a.h
  otherLine : ∀ b, s.a.h.second = some b → Related s (other s.a b)
  ordinary : s.shape.debtor = ⟨false,false⟩
  strict : ∀ e ∈ s.pay :: History.cash s.a.h, e.time ≠ (event s).happened
  accepts : Mortal.Accepted (event s) r.row.grant r.asOf r.seen
  apart : r.row.grant.heir ≠ lender s
  distinct : r.row.grant.heir ≠ payer s
  full : r.complete = .yes
  inventory : EventKeys.Unique (keys [r.row])
  value : Portfolio.total (r.row.assets.map Asset.value) = r.row.grant.value
  total : r.row.grant.value = r.total

theorem certified_iff (s r) : certified s r = true ↔ Certified s r := by
  have ok : s.a.h.second.all (fun b => related s (other s.a b)) = true ↔
      ∀ b, s.a.h.second = some b → Related s (other s.a b) := by
    cases s.a.h.second <;> simp [Option.all,related_iff]
  simp only [certified,Bool.and_eq_true,beq_iff_eq,related_iff,ok,List.all_eq_true,
    bne_iff_ne,Mortal.authorized,EventKeys.distinct_iff,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩,
    fun v => ⟨v.observed,v.proof,v.reported,v.seen,v.main,v.otherLine,v.ordinary,
      v.strict,v.accepts,v.apart,v.distinct,v.full,v.inventory,v.value,v.total⟩⟩



def opened (s : Ticket) (b : Bond) (t : Moment) : Bond :=
  if t.earlier (event s).happened then b else {b with creditor := lender s}

def file (s : Ticket) (b : Bond) : Mortal.Case := ⟨b,s.shape,.debtor,event s,[]⟩

def now (r : Survey) (b : Bond) := {b with debtor := r.row.grant.heir}

def enforced (s : Ticket) (r : Survey) (b : Bond) :=
  Mortal.enforce (file s b) r.row.grant r.asOf r.seen true false false

theorem succession_iff (s r b y n) (c : Certified s r) :
    enforced s r b = some (y,.separate,n) ↔
      b.debtor ≠ b.creditor ∧ b.debtor = (event s).who ∧ 0 < b.units ∧
      r.row.grant.heir ≠ b.creditor ∧ y = now r b ∧ n = min b.units (usable r.row) := by
  have past : (event s).happened.through r.asOf = true := by
    have t := c.accepts.2.2.2.1
    have w := c.accepts.2.2.2.2.1
    rw [Moment.before_iff] at t
    rw [Moment.through_iff] at w ⊢
    omega
  have changeOfParty : Mortal.acquire (file s b) r.row.grant r.asOf r.seen true = some y ↔
      b.debtor ≠ b.creditor ∧ b.debtor = (event s).who ∧ 0 < b.units ∧ y = now r b := by
    have rule := inherited_iff (file s b) r.row.grant r.asOf r.seen y
    have good : Trace.Admissible (α := Delivery) [] := .nil
    simpa [file,Inheritance.File.Principal.Basis,Mortal.Good,past,c.ordinary,c.accepts,unpaid,heirDebt,volume,
      now,good,and_assoc] using rule
  rw [enforced,Mortal.recovery,changeOfParty]
  constructor
  · rintro ⟨⟨d,h,p,rfl⟩,v,⟨_,n⟩ | ⟨bad,_⟩⟩
    · exact ⟨d,h,p,v,rfl,n⟩
    cases bad
  rintro ⟨d,h,p,v,rfl,n⟩
  exact ⟨⟨d,h,p,rfl⟩,v,.inl ⟨rfl,n⟩⟩



def address (s : Ticket) (r : Survey) (t : Moment) : Option Person :=
  if t.earlier (event s).happened then some (event s).who
  else if r.row.grant.date.through t then some r.row.grant.heir else none

structure Passage where
  atDeath : Bond
  whenPaid : Option Person
  current : Bond

  initialLimit : Nat
  deriving Repr, DecidableEq

def follow (s : Ticket) (r : Survey) (b : Bond) (t : Moment) : Option Passage := do
  let o := opened s b t
  let (y,f,m) ← enforced s r o
  if f == Unity.Fate.separate then
    some ⟨o,address s r t,{y with creditor := b.creditor},m⟩
  else none

def course (s : Ticket) (r : Survey) (b : Bond) (t : Moment) : Passage :=
  ⟨opened s b t,address s r t,now r b,min b.units (usable r.row)⟩

theorem follows (s r b t) (c : Certified s r)
    (who : b.debtor = (event s).who) (pos : 0 < b.units)
    (dk : (event s).who ≠ lender s) (dp : (event s).who ≠ b.creditor)
    (different : r.row.grant.heir ≠ b.creditor) :
    enforced s r (opened s b t) = some (now r (opened s b t),.separate,min b.units (usable r.row)) ∧
    follow s r b t = some (course s r b t) := by
  have valid : enforced s r (opened s b t) =
      some (now r (opened s b t),.separate,min b.units (usable r.row)) := by
    rw [succession_iff _ _ _ _ _ c]
    unfold opened
    split
    · exact ⟨by rw [who]; exact dp,who,pos,different,rfl,rfl⟩
    exact ⟨by change b.debtor ≠ _; rw [who]; exact dk,who,pos,c.apart,rfl,rfl⟩
  refine ⟨valid,?_⟩
  simp only [follow,valid,Option.bind_some,beq_self_eq_true,if_true]
  unfold course opened
  split <;> rfl

theorem timing (s r b t) (c : Certified s r) (who : b.debtor = (event s).who)
    (apart : t ≠ (event s).happened) :
    let d := (event s).happened
    let state := Mortal.phase b s.shape .debtor (event s) t true
    let u := course s r b t
    (t.earlier d = true ↔ state = .original ∧ u.atDeath = b ∧ u.whenPaid = some b.debtor) ∧
    (d.earlier t = true ↔ state = .estate ∧ u.atDeath = {b with creditor := lender s} ∧
       u.whenPaid = (if r.row.grant.date.through t then some r.row.grant.heir else none)) := by
  have alt : t.earlier (event s).happened = true ∨ (event s).happened.earlier t = true :=
    (Moment.total _ _).imp_right (fun h => h.resolve_left apart)
  rcases alt with h | h
  · have no : (event s).happened.through t = false := by
      apply Bool.eq_false_iff.mpr; intro bad
      rw [Moment.through_iff] at bad; rw [Moment.before_iff] at h; omega
    have g : (event s).happened.earlier t = false := by
      apply Bool.eq_false_iff.mpr; intro bad
      rw [Moment.before_iff] at h bad; omega
    simp [course,opened,address,Mortal.phase,Mortal.affected,h,g,no,who]
  have no : t.earlier (event s).happened = false := by
    apply Bool.eq_false_iff.mpr; intro bad
    rw [Moment.before_iff] at h bad; omega
  have past : (event s).happened.through t = true := by simp [Moment.through,h]
  simp [course,opened,address,Mortal.phase,Mortal.affected,Mortal.party,Mortal.permits,
    Mortal.strict,Mortal.nature,c.ordinary,no,h,past,who]

theorem endpoints (s w z) (run : transfer s = some (w,z)) :
    let h := s.a.h
    let e := s.pay
    e.what.forKey = h.cover.guaranty.id ∧ e.what.forKey ≠ s.key ∧
    e.what.giver = payer s ∧ e.what.recipient = lender s ∧
    h.cut.earlier e.time = true ∧ e.time.through s.time = true ∧
    z.successor = {h.main.source.debt with creditor := payer s, units := z.successor.units} ∧
    z.terms = h.main.terms ∧ z.date = e.time ∧ 0 < z.successor.units ∧
    History.fromDebtor h + History.acquired h z + z.held = h.main.source.debt.units ∧
    Law (Single.fund h.cover (History.net h) h.main.terms e w) s.time := by
  obtain ⟨_,_,l,p⟩ := (process_iff ..).mp run
  obtain ⟨id,ne,giver,payee,_⟩ := Single.credited _ _ _ _ _ _ _ _ p
  obtain ⟨bond,terms,date,_⟩ := Single.identity _ _ _ _ _ _ _ _ p
  obtain ⟨_,_,ord,_,_,_,doc⟩ := History.necessary _ _ _ _ _ _ _ _ p
  simp only [Routes.Tape.valid,Bool.and_eq_true] at doc
  have result := (Transfer.together ..).mpr ((Single.trace ..).mp p).2.2
  have law := ((title ..).mp result).1
  have sz := (extent _ _ _ result).2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,pos,_⟩,_⟩ := ((title ..).mp result).1
  have sum := ((amount_iff s _ _ _).mp ⟨w,z,run,rfl,rfl,rfl⟩).2.1
  refine ⟨id,by rw [l.2.2.2.1];exact ne,giver,payee,doc.1.1.2,((Bool.and_eq_true ..).mp ord).1,
    bond,terms,date,sz ▸ pos,?_,law⟩
  unfold History.acquired
  omega

theorem parties (s r w z) (run : transfer s = some (w,z)) (c : Certified s r) :
    (event s).who ≠ lender s ∧ (event s).who ≠ payer s ∧ lender s ≠ payer s := by
  have within := ((transfer_iff ..).mp run).1.2.2.2.1
  obtain ⟨_,d,k,_⟩ := ((process_iff ..).mp run).1.first
  rw [← c.main.2.2.1,lender,payer,d,k]
  exact ⟨Ne.symm within.1.2.2.1,within.1.1,within.1.2.1⟩


def path (s : Ticket) (r : Survey) := do
  let (_,z) ← transfer s
  guard (certified s r)
  follow s r z.successor z.date

theorem path_iff (s r u) :
    let h := s.a.h
    let q := min (History.maximum h) s.pay.what.units
    path s r = some u ↔ Facts s ∧ Certified s r ∧
      u = course s r {h.main.source.debt with creditor := payer s, units := q} s.pay.time := by
  intro h q
  cases a : transfer s with
  | none =>
    have no : ¬ Facts s := fun f => by
      have bad := (transfer_iff s _ _).mpr ⟨f,rfl,rfl⟩
      rw [a] at bad
      cases bad
    simp [path,a,no]
  | some y =>
    obtain ⟨w,z⟩ := y
    obtain ⟨f,_,eq⟩ := (transfer_iff ..).mp a
    cases g : certified s r with
    | false => simp [path,guard,a,g,← certified_iff]
    | true =>
      have c := (certified_iff ..).mp g
      obtain ⟨dk,dp,_⟩ := parties _ _ _ _ a c
      have pos := (endpoints _ _ _ a).2.2.2.2.2.2.2.2.2.1
      rw [eq] at pos
      have go := (follows s r {h.main.source.debt with creditor := payer s, units := q}
        s.pay.time c c.main.2.2.1 pos dk dp c.distinct).2
      simp only [path,a,eq,Option.bind_some,guard,g,if_true,pure,Option.pure_def]
      change follow s r {h.main.source.debt with creditor := payer s, units := q} s.pay.time = some u ↔ _
      rw [go]
      simp [c,f,eq_comm]



def earlierPath (s : Ticket) (r : Survey) (j : Cession.Receipt) := do
  let b ← locate s.a j.delivery.what.forKey
  follow s r {b.source.debt with creditor := payer s, units := j.attributed} j.delivery.time

theorem priorPassage (s r w z xs j ys) (run : transfer s = some (w,z))
    (c : Certified s r) (atRow : s.a.h.entries = xs ++ j :: ys) :
    let a := s.a
    let u := History.tally a.h.main.source.debt.key xs
    let k := j.delivery.what.forKey
    let e := Single.original j
    ∃ b m v, locate a k = some b ∧
      Single.process (applied a u b) (balanceAt a u b) b.terms (Dates.point a k)
        e.time e = some (m,v) ∧
      v.successor = {b.source.debt with creditor := payer s, units := j.attributed} ∧
      v.terms = b.terms ∧ v.date = e.time ∧ v.held + j.attributed = (balanceAt a u b).due ∧
      e.time ≠ (event s).happened ∧ v.successor.debtor = (event s).who ∧
      earlierPath s r j = some (course s r v.successor v.date) := by
  intro a u k e
  have book := ((process_iff ..).mp run).1
  obtain ⟨b,d,m,v,l,_,_,_,_,step,_,_,_,id,date,terms,_,_,sum,_⟩ :=
    previous _ _ _ _ book atRow
  have people : b.source.debt.debtor = (event s).who ∧
      (applied a u b).guaranty.surety = payer s := by
    rcases (locate_iff ..).mp l with ⟨_,rfl⟩ | ⟨ne,sec,key,_⟩
    · refine ⟨c.main.2.2.1,?_⟩
      unfold applied
      cases a.separate <;> simp [a,payer,History.adjusted]
    have rel := c.otherLine b sec
    refine ⟨rel.2.2.1,?_⟩
    have diff : b.source.debt.key ≠ a.h.main.source.debt.key := key.symm ▸ ne
    have r : (a.separate.getD a.h.cover).guaranty.surety = payer s := rel.2.2.2.2
    cases i : a.separate <;> simp [applied,i,diff] at r ⊢ <;> exact r
  have id' : v.successor = {b.source.debt with creditor := payer s, units := j.attributed} := by
    rw [← people.2]; exact id
  have result := (Transfer.together ..).mpr ((Single.trace ..).mp step).2.2
  have sz := (extent _ _ _ result).2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,pos,_⟩,_⟩ := ((title ..).mp result).1
  have positive : 0 < v.successor.units := sz ▸ pos
  obtain ⟨dk,dp,_⟩ := parties _ _ _ _ run c
  have who : v.successor.debtor = (event s).who := by rw [id']; exact people.1
  have cr : v.successor.creditor = payer s := by rw [id']
  have pathOK := (follows s r v.successor v.date c who positive dk
    (by rw [cr]; exact dp) (by rw [cr];exact c.distinct)).2
  have mem : e ∈ History.cash a.h := by
    rw [History.cash,← book.originals]
    apply List.mem_map_of_mem Prod.snd
      (List.mem_map_of_mem History.original (show j ∈ a.h.entries from ?_))
    rw [atRow]
    exact Joint.append.mpr (.inr (List.mem_cons_self ..))
  refine ⟨b,m,v,l,step,id',terms,date,(Nat.add_comm ..).trans sum,
    c.strict e (List.mem_cons_of_mem _ mem),who,?_⟩
  simp only [earlierPath,l,Option.bind_some]
  rw [id',date] at pathOK ⊢
  exact pathOK



def inspect (s : Ticket) (r : Survey) (j : Cession.Receipt) :=
  if (transfer s).isSome && certified s r && decide (j ∈ s.a.h.entries)
  then earlierPath s r j else none

theorem inspect_iff (s r j u) :
    inspect s r j = some u ↔ Facts s ∧ Certified s r ∧
      (∃ xs ys, s.a.h.entries = xs ++ j :: ys) ∧
      ∃ b, locate s.a j.delivery.what.forKey = some b ∧
        u = course s r {b.source.debt with creditor := payer s, units := j.attributed}
          j.delivery.time := by
  have eligible : (transfer s).isSome = true ↔ Facts s := by
    rw [Option.isSome_iff_exists]
    exact ⟨fun ⟨⟨_,_⟩,a⟩ => ((transfer_iff ..).mp a).1,
      fun f => ⟨(_,_),(transfer_iff ..).mpr ⟨f,rfl,rfl⟩⟩⟩
  have position : j ∈ s.a.h.entries ↔ ∃ xs ys, s.a.h.entries = xs ++ j :: ys := by
    constructor
    · generalize s.a.h.entries = es
      induction es with
      | nil => intro h; cases h
      | cons e es ih =>
        intro h
        rcases List.mem_cons.mp h with rfl | m
        · exact ⟨[],es,rfl⟩
        obtain ⟨xs,ys,t⟩ := ih m
        exact ⟨e::xs,ys,by rw [t]; rfl⟩
    rintro ⟨xs,ys,h⟩
    rw [h]; exact Joint.append.mpr (.inr (List.mem_cons_self ..))
  have permitted : ((transfer s).isSome && certified s r && decide (j ∈ s.a.h.entries)) = true ↔
      Facts s ∧ Certified s r ∧ ∃ xs ys, s.a.h.entries = xs ++ j :: ys := by
    simp only [Bool.and_eq_true,eligible,certified_iff,decide_eq_true_eq,position,and_assoc]
  unfold inspect
  split
  · rename_i h
    obtain ⟨f,c,xs,ys,atRow⟩ := permitted.mp h
    have run := (transfer_iff s _ _).mpr ⟨f,rfl,rfl⟩
    obtain ⟨b,_,v,l,_,id,_,d,_,_,_,ok⟩ := priorPassage _ _ _ _ _ _ _ run c atRow
    rw [id,d] at ok
    rw [ok,Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨f,c,⟨xs,ys,atRow⟩,b,l,rfl⟩
    rintro ⟨_,_,_,b',found,rfl⟩
    rw [Option.some.inj (l.symm.trans found)]
    rfl
  rename_i h
  constructor
  · intro bad; cases bad
  rintro ⟨f,c,v,_⟩
  exact False.elim (h (permitted.mpr ⟨f,c,v⟩))

end Dogma.Personal.Transfer.Heirs.HeirBefore
