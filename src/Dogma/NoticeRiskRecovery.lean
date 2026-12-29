import Dogma.NoticeRiskPayment
import Dogma.Redress




set_option autoImplicit false
namespace Dogma.Cession.NoticeRisk
open Bank (Placement)
open Forward (Pay)

structure Later where
  cut : Moment
  inventory : Evidence
  remit : Option Forward.Remit
  attributed : Evidence
  otherTerms : Evidence
  deriving Repr, DecidableEq

def Later.events (u : Later) : Forward.Later := ⟨none,u.remit⟩
def Later.wired (u : Later) := Forward.wired u.events

def History (x : Placement) (p : Pay) (f : Post) (u : Later) :=
  Payment x p ∧ retained x = 0 ∧ p.what.recipient = x.m.old ∧ Settled x.m p.time f ∧
  u.inventory = .yes ∧ (∀ a ∈ Forward.rows p u.events, a.time.through u.cut = true) ∧
  Forward.Justified x.r x.m p u.events



def ledger (x : Placement) (p : Pay) (f : Post) (u : Later) : Option Forward.Account := do
  guard (accepts x p && retained x == 0 && p.what.recipient == x.m.old && complete x.m p.time f &&
    u.inventory == .yes && (Forward.rows p u.events).all (fun a => a.time.through u.cut))
  Forward.audit x.r x.m (.agreement x.bargain) (Bank.allowed x) f.box p u.events u.attributed

theorem ledger_iff (x p f u out) : ledger x p f u = some out ↔
    History x p f u ∧
    Forward.audit x.r x.m (.agreement x.bargain) (Bank.allowed x) f.box p u.events u.attributed
      = some out := by
  have useful := @Forward.exact x.r x.m (.agreement x.bargain) (Bank.allowed x) f.box p
    u.events u.attributed out
  simp [ledger,guard,accepts_iff,complete_iff,List.all_eq_true,History,useful,and_assoc]
  intros
  assumption


theorem possible (x p f u) : (∃ out, ledger x p f u = some out) ↔ History x p f u := by
  constructor
  · rintro ⟨out,h⟩
    exact ((ledger_iff ..).mp h).1
  intro h
  obtain ⟨pay,full,old,determined,_,_,just⟩ := id h
  obtain ⟨⟨s,placed⟩,date⟩ := pay.1
  have change := ((Bank.place_iff ..).mp placed).2.2.2.2
  obtain ⟨sum,share,_⟩ := Bank.parts _ _ _ placed
  have zero : s.prior.b.units = 0 := by unfold retained at full; omega
  have moved : ∃ z, Mail.transfer (Mail.beginAt x.r) x.m (.agreement x.bargain)
      (Bank.allowed x) = some z :=
    ⟨_,(Mail.step_iff ..).mpr ⟨s,change,zero,rfl⟩⟩
  have q := pay.2.2.1
  rw [old,← (parties pay.1).1.2.2.2.1] at q
  have onOld := (Mail.Fiction.record x.r x.m (.agreement x.bargain) (Bank.allowed x)
    f.box p _).mpr ⟨moved,Ne.symm pay.2.1,date,q,determined.2.1,
      determined.2.2.imp (silent_iff ..).mp (prior_iff ..).mp,rfl⟩
  refine ⟨Forward.close (Mail.entry f.box (Mail.Fiction.opened x.r x.m) p)
      u.events u.attributed,(ledger_iff ..).mpr ⟨h,?_⟩⟩
  exact (Forward.exact ..).mpr ⟨onOld,just,rfl⟩



theorem bridge {x p f u out} (h : ledger x p f u = some out) :
    ∃ r, book x p f = some r ∧ out.initial.event = p ∧
      out.initial.capacity = .previous ∧ out.initial.actualHolder = x.m.next ∧
      out.initial.credited = least r ∧ out.initial.balance = balance x r ∧
      out.cash = u.wired := by
  obtain ⟨⟨pay,full,old,settled,_⟩,act⟩ := (ledger_iff ..).mp h
  have a := (book_iff x p f _).mpr ⟨pay,.inr settled,rfl⟩
  obtain ⟨_,c,e,v,b,_,w⟩ := Mail.Fiction.formal ((Forward.exact ..).mp act).1
  have cash := (Forward.totals _ _ _ _ _ _ _ _ _ act).2.1
  simp only [Forward.directAmt, Later.events, Option.map, Option.getD, Nat.zero_add] at cash
  refine ⟨_,a,e,c,v,?_,?_,cash⟩
  all_goals
    have sum := (parties pay.1).2.1
    have bal := (account a).2.1
    have side := (account a).2.2.2 old
    have cap := pay.2.2.2.1
    rcases settled.2.2 with k | k
    · have part := (side.2.2 k).1
      simp [(silent_iff ..).mp k] at w
      omega
    · have part := side.2.1 k
      have arrived := Mail.Fiction.noticed (b:=f.box) (m:=x.m) (t:=p.time) ((prior_iff ..).mp k)
      simp [arrived] at w
      omega



def due (x : Placement) (p : Pay) (f : Post) (u : Later) : Option Nat := do
  let a ← ledger x p f u
  guard (u.otherTerms == .no)
  a.stillToSend

theorem due_iff {x p f u out} (h : ledger x p f u = some out) (n : Nat) :
    due x p f u = some n ↔ u.otherTerms = .no ∧
      ((SilentAt x.m p.time f ∧ n + u.wired = p.what.units) ∨
       (Prior x.m p.time f ∧
        ((u.attributed = .yes ∧ n + u.wired = p.what.units) ∨
         (u.attributed = .no ∧ n = 0) ∨
         (u.attributed = .unknown ∧ p.what.units = u.wired ∧ n = 0)))) := by
  obtain ⟨⟨pay,_,_,known,_,_,j⟩,act⟩ := (ledger_iff ..).mp h
  have limit : u.wired ≤ p.what.units := by
    cases eq : u.events.remit with
    | none => simp [Later.wired,Forward.wired,eq]
    | some v => simpa [Later.wired,Forward.wired,eq] using (j.2.2.2.2 v eq).2.2.2
  obtain ⟨_,_,_,_,_,total,w⟩ := Mail.Fiction.formal ((Forward.exact ..).mp act).1
  have cap := pay.2.2.2.1
  have pos := pay.2.2.1.2.2.2
  rw [show due x p f u = some n ↔ u.otherTerms = .no ∧ out.stillToSend = some n by
        simp [due,h,guard], Forward.remainder _ _ _ _ _ _ _ _ _ _ act]
  change Forward.wired u.events ≤ p.what.units at limit
  unfold Later.wired
  rcases known.2.2 with s | s
  · simp [(silent_iff ..).mp s,Nat.min_eq_right cap] at w
    have zero : out.initial.unapplied = 0 := by omega
    simp [s,show ¬ Prior x.m p.time f from fun a => exclusive a s,zero,w]
    omega
  · have seen := Mail.Fiction.noticed (b:=f.box) (m:=x.m) (t:=p.time) ((prior_iff ..).mp s)
    simp [seen] at w
    have nonzero : out.initial.unapplied ≠ 0 := by omega
    cases u.attributed <;> simp [s,exclusive s,nonzero,w] <;> omega

theorem once {x p f u out} (h : ledger x p f u = some out)
    (s : SilentAt x.m p.time f) :
    out.balance = out.initial.balance ∧ out.byForward = 0 ∧ out.alreadyPaid = u.wired ∧
      out.balance + p.what.units = x.r.b.units := by
  have act := ((ledger_iff ..).mp h).2
  have no : Mail.Fiction.priorLetter f.box p.time x.m = false :=
    Bool.eq_false_iff.mpr (fun a => exclusive ((prior_iff ..).mpr a) s)
  obtain ⟨a,b,_⟩ := Forward.onlyOnce _ _ _ _ _ _ _ _ _ act no
  obtain ⟨k,_,d,_⟩ := Forward.totals _ _ _ _ _ _ _ _ _ act
  obtain ⟨_,_,_,_,sum,_,v⟩ := Mail.Fiction.formal ((Forward.exact ..).mp act).1
  have cap := ((ledger_iff ..).mp h).1.1.2.2.2.1
  simp [(silent_iff ..).mp s,Nat.min_eq_right cap] at v
  change 0 = out.inPerson + out.overDirect at d
  exact ⟨by omega,a,b,by omega⟩



theorem protectedPayment {x p f u out} (h : ledger x p f u = some out)
    (s : SilentAt x.m p.time f) :
    difference x p f (add f x.m x.m.next x.m.date) = some p.what.units ∧
    out.balance + p.what.units = x.r.b.units ∧ out.cash = u.wired ∧
    ∀ n, due x p f u = some n ↔ u.otherTerms = .no ∧ n + out.cash = p.what.units := by
  obtain ⟨pay,full,old,known,_⟩ := ((ledger_iff ..).mp h).1
  have ok := (inspect_iff x p.time f _).mpr ⟨pay.1,known,rfl⟩
  have timely : Timely x.m p.time x.m.next x.m.date :=
    ⟨.inr rfl,by simp [Moment.through],pay.1.2⟩
  obtain ⟨_,_,_,_,_,_,_,cash⟩ := bridge h
  refine ⟨(causal_iff ok timely _ pay.2.2.1.2.2.2).mpr
    ⟨pay,(risk_iff ok _).mpr ⟨rfl,s⟩,old,by simp [full]⟩,
    (once h s).2.2.2,cash,?_⟩
  intro n
  simp [due_iff h,s,cash,show ¬ Prior x.m p.time f from fun a => exclusive a s]






structure CostFile where
  transfer : Move
  origin : Key
  contract : Deal
  internalKey : Key
  expense : Pay
  verified : Evidence
  asOf : Moment
  breach : Redress.Breach
  caused : Evidence
  basis : Evidence
  damageKey : Key
  deriving Repr, DecidableEq

def outlay (x : Placement) (p : Pay) (u : Later) (c : CostFile) : Option Nat := do
  let a := c.expense
  guard (c.transfer == x.m && c.origin == p.uid && c.verified == .yes &&
    a.uid != p.uid && a.uid != x.m.id && u.remit.toList.all (fun v => v.send.uid != a.uid) &&
    a.what.giver == x.m.next && a.what.recipient != x.m.next &&
    a.what.recipient != x.m.old && a.what.recipient != x.m.debtor &&
    a.what.object == .money x.unit && u.cut.earlier a.time && a.time.through c.asOf &&
    decide (0 < a.what.units))
  return a.what.units

def Spent (x : Placement) (p : Pay) (u : Later) (c : CostFile) :=
  let a := c.expense
  c.transfer = x.m ∧ c.origin = p.uid ∧ c.verified = .yes ∧
    a.uid ≠ p.uid ∧ a.uid ≠ x.m.id ∧ (∀ v ∈ u.remit.toList, v.send.uid ≠ a.uid) ∧
    a.what.giver = x.m.next ∧ a.what.recipient ≠ x.m.next ∧
    a.what.recipient ≠ x.m.old ∧ a.what.recipient ≠ x.m.debtor ∧
    a.what.object = .money x.unit ∧ u.cut.earlier a.time = true ∧
    a.time.through c.asOf = true ∧ 0 < a.what.units

theorem outlay_iff (x p u c n) : outlay x p u c = some n ↔
    Spent x p u c ∧ c.expense.what.units = n := by
  simp [outlay,guard,Spent,List.all_eq_true,and_assoc,Nat.pos_iff_ne_zero]

def incident (x : Placement) (u : Later) (c : CostFile) (remaining : Nat) : Redress.Incident :=
  ⟨⟨c.internalKey,c.contract,x.m.id,.agreement,x.m.old,x.m.next,
    .doAct,.money x.unit,remaining⟩,u.cut,c.breach⟩

def harm (x : Placement) (c : CostFile) (n : Nat) : Redress.Loss :=
  ⟨c.damageKey,c.contract,c.internalKey,x.m.next,x.m.old,c.expense.time,
    c.caused == .yes,x.unit,n⟩




def repairLoss (x : Placement) (p : Pay) (f : Post) (u : Later) (c : CostFile) : Option Nat := do
  let k ← due x p f u
  guard (0 < k ∧ c.breach ≠ .none ∧ c.caused = .yes)
  outlay x p u c

theorem repair_iff (x p f u c n) : repairLoss x p f u c = some n ↔
    ∃ k, due x p f u = some k ∧ 0 < k ∧ c.breach ≠ .none ∧
      c.caused = .yes ∧ Spent x p u c ∧ c.expense.what.units = n := by
  cases e : due x p f u <;> simp [repairLoss,e,guard,outlay_iff,and_assoc]



def damages (x : Placement) (p : Pay) (f : Post) (u : Later) (c : CostFile) : Option Bond := do
  let k ← due x p f u
  guard (0 < k ∧ c.internalKey ≠ x.m.key ∧ c.damageKey ≠ x.m.key)
  let n ← outlay x p u c
  Redress.consequence (incident x u c k) c.asOf (harm x c n) (c.basis == .yes)

theorem damages_iff (x p f u c b) : damages x p f u c = some b ↔
    ∃ k, due x p f u = some k ∧ 0 < k ∧ c.internalKey ≠ x.m.key ∧ c.damageKey ≠ x.m.key ∧
      Spent x p u c ∧ c.breach ≠ .none ∧ c.caused = .yes ∧ c.basis = .yes ∧
      c.damageKey ≠ c.internalKey ∧
      b = ⟨c.damageKey,c.contract,c.internalKey,.derived c.internalKey,x.m.old,x.m.next,
        .doAct,.money x.unit,c.expense.what.units⟩ := by
  simp only [damages,bind,Option.bind_eq_some,guard]
  constructor
  · rintro ⟨k,d,_,g,n,paid,h⟩
    split at g
    · rename_i valid
      obtain ⟨a,rfl⟩ := (outlay_iff ..).mp paid
      obtain ⟨i,z,v,rfl⟩ := (Redress.cause ..).mp h
      exact ⟨k,d,valid.1,valid.2.1,valid.2.2,a,i.1,eq_of_beq i.2.2.2.2.2.2.1,eq_of_beq z,v,rfl⟩
    contradiction
  · rintro ⟨k,d,kp,ik,dk,a,breach,cause,basis,fresh,rfl⟩
    refine ⟨k,d,(),by rw [if_pos ⟨kp,ik,dk⟩]; rfl,_,(outlay_iff ..).mpr ⟨a,rfl⟩,
      (Redress.cause ..).mpr ⟨?_,by simp [basis],fresh,rfl⟩⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,after,cut,pos⟩ := a
    exact ⟨breach,by simp only [incident,harm,Moment.inside,cut,Bool.and_true]; simp [Moment.through,after],
      rfl,rfl,rfl,rfl,by simp [harm,cause],pos⟩

theorem distinctClaim (x p f u c b) :
    damages x p f u c = some b ↔
      repairLoss x p f u c = some b.units ∧ c.basis = .yes ∧ c.internalKey ≠ x.m.key ∧
      c.damageKey ≠ x.m.key ∧ c.damageKey ≠ c.internalKey ∧
      b = ⟨c.damageKey,c.contract,c.internalKey,.derived c.internalKey,x.m.old,x.m.next,
        .doAct,.money x.unit,c.expense.what.units⟩ := by
  rw [damages_iff,repair_iff]
  constructor
  · rintro ⟨k,d,h,i,j,e,g,r,a,s,rfl⟩
    exact ⟨⟨k,d,h,g,r,e,rfl⟩,a,i,j,s,rfl⟩
  · rintro ⟨⟨k,d,h,g,r,e,_⟩,a,i,j,s,rfl⟩
    exact ⟨k,d,h,i,j,e,g,r,a,s,rfl⟩

end Dogma.Cession.NoticeRisk
