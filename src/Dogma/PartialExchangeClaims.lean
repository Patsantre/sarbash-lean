import Dogma.PartialExchangeLoss




set_option autoImplicit false
namespace Dogma.PartialExchange
open Exchange Exchange.Batch Redress Redress.ExchangeFile

def excess (d : Ledger) (a : Act) (t : Moment) : Option Nat := do
  if !notice d a t then none else
  let z ← read d a.time
  if ground d a.time z && decide (room d z < a.amount ∧ a.amount ≤ openPrice d.o z)
    then some (a.amount - room d z) else none

def Over (d : Ledger) (a : Act) (t : Moment) (n : Nat) :=
  Notice d a t ∧ ∃ z, Facts d a.time z ∧ Ground d a.time z ∧
    0 < n ∧ n ≤ earned d z ∧ room d z + n = a.amount

theorem excess_iff (d a t n) : excess d a t = some n ↔ Over d a t n := by
  cases h : read d a.time with
  | none => simp [excess,Over,←read_iff,h,bind,Option.bind]
  | some z =>
    have j := (splitPrice _ _ _ ((read_iff ..).mp h)).2.2
    cases u : notice d a t <;> cases v : ground d a.time z <;>
      simp [excess,Over,←read_iff,h,bind,Option.bind,←notice_iff,←ground_iff,u,v] <;> omega

theorem beyond (d a t n) (h : Over d a t n) : ¬ Lawful d a t := by
  obtain ⟨_,z,g,_,pos,_,k⟩ := h
  rintro ⟨_,w,p,_,_,_,u,v,_⟩
  cases ((read_iff ..).mpr g).symm.trans ((read_iff ..).mpr p)
  obtain ⟨m,l⟩ := parts _ _ _ _ (batch _ _ _ g)
  change acceptedValue d.o z + a.amount ≤ d.o.cash.units at v
  unfold room at k
  omega



inductive Origin where
  | principal
  | independent
  | act (a : Act)
  deriving DecidableEq, Repr

structure Petition where
  f : Fault.File
  x : Loss
  origin : Origin



  unit : Option Nat := none
  deriving DecidableEq, Repr

def objection (p : Petition) (a : Act) (t : Moment) : Fault.Refusal.Objection :=
  ⟨p.f.facts,Fault.degree p.f t,p.f.review,p.f.breach,⟨a.v,p.f.breach.debt,p.x⟩⟩

def target (d : Ledger) (a : Act) (p : Petition) (t : Moment) :=
  p.origin == .act a && separate d p.x &&
    p.unit.all (fun i => decide (0 < i ∧ i ≤ a.amount)) &&
    p.f.breach == Fault.Refusal.refusal d.sale a.v &&
    Recovery.fits d.sale a.v t (objection p a t).reason

def Target (d : Ledger) (a : Act) (p : Petition) (t : Moment) :=
  p.origin = .act a ∧ Separate d p.x ∧ (∀ i, p.unit = some i → 0 < i ∧ i ≤ a.amount) ∧
    p.f.breach = ⟨d.o.cash,a.time,.missing⟩ ∧
    Recovery.Direct d.sale a.v t (objection p a t).reason

theorem target_iff (d a p t) : target d a p t = true ↔ Target d a p t := by
  cases h : p.unit <;> simp [target,Target,h,Option.all,separate_iff,Recovery.exactAct,
    Fault.Refusal.refusal,Ledger.sale,Act.time,and_assoc]

def defend (d : Ledger) (s : Side) (choice : Option Act) (p : Petition) (t : Moment) := do
  let a ← choice
  if s == Side.seller && target d a p t && used d a t then
    some (Fault.Refusal.dossier (objection p a t) t)
  else none

def Protected (d : Ledger) (s : Side) (choice : Option Act) (p : Petition) (t : Moment) :=
  s = .seller ∧ ∃ a, choice = some a ∧ Target d a p t ∧ Lawful d a t

theorem defend_iff (d s choice p t f) : defend d s choice p t = some f ↔
    s = .seller ∧ ∃ a, choice = some a ∧ Target d a p t ∧ Lawful d a t ∧
    Fault.Refusal.dossier (objection p a t) t = f := by
  cases choice <;> simp [defend,bind,Option.bind,target_iff,used_iff,and_assoc]

theorem protected_iff (d s choice p t) :
    (defend d s choice p t).isSome = true ↔ Protected d s choice p t := by
  cases choice <;> simp [Protected,Option.isSome_iff_exists,defend_iff]



theorem lawful (d s choice p t f) (ok : defend d s choice p t = some f) (u w) :
    f.breach = p.f.breach ∧ f.breach.kind = .missing ∧
    Fault.resolve u w f t = .lawful ∧ (∀ l, Fault.award u w f t l = none) ∧
    Fault.observedBearer u f t = none := by
  obtain ⟨_,a,_,⟨_,_,_,eq,_⟩,⟨n,_⟩,rfl⟩ := (defend_iff ..).mp ok
  obtain ⟨⟨z,g⟩,_,_,_,_,le,_⟩ := n
  have diff : p.f.breach.debt.debtor ≠ p.f.breach.debt.creditor := by
    rw [eq]
    exact (faceLinked _ _ _ g .seller).2.2.1
  have stamp : p.f.breach.event.through t = true := by rw [eq];exact le
  have early : t.earlier p.f.breach.event = false := by
    rw [←Bool.not_eq_true,Moment.before_iff]
    rw [Moment.through_iff] at stamp
    omega
  have reflT : t.through t = true := (Moment.through_iff ..).mpr (.inr ⟨rfl,Nat.le_refl _⟩)
  have rg : Fault.Regular (Fault.Refusal.dossier (objection p a t) t) t := by
    cases h : Fault.degree p.f t <;>
      simp [Fault.Regular,Fault.Refusal.dossier,objection,Fault.invalidRecord,Fault.obstacleRows,
        Fault.aliases,Fault.attributed,h,Option.any,stamp,early,diff]
  have wrong : Fault.visible (Fault.Refusal.dossier (objection p a t) t).wrongful
      (Fault.record (Fault.Refusal.dossier (objection p a t) t).close t) = .no := by
    simp [Fault.Refusal.dossier,Fault.visible,Fault.record,reflT]
  exact ⟨rfl,congrArg Incident.kind eq,Fault.Refusal.noClaim u w _ _ rg wrong⟩


theorem full (d a t) (n : Notice d a t) (h : Facts d a.time ⟨0,0⟩)
    (all : a.amount = d.o.cash.units) (late : d.supplyDue.earlier a.time = true) :
    Lawful d a t ↔ effective (Recovery.asOf d.sale t) a.v t false = true := by
  obtain ⟨⟨z,g⟩,deal,key,who,toParty,le,fresh⟩ := n
  have sep : distinctChoice (Recovery.asOf d.sale t) a.v t = true := by
    apply (distinctChoice_iff ..).mpr
    intro e emp time
    exact fresh e (List.mem_filter.mp emp).1 time
  have dir : directed (Recovery.asOf d.sale t).p.second a.v.declaration t = true :=
    (directed_iff ..).mpr ⟨deal,key,who,toParty,le⟩
  have base : Rest.basis (Recovery.asOf d.sale t) a.v.declaration.what.who a.time false := by
    refine ⟨connected _ _ _ g,who,g.2.1,h.2.2.1.1.2.2.1,?_,.inl late⟩
    change Received d.o.lot a.time (seen d.rows t) 0
    rw [← received_iff,visibleVolume _ _ _ _ le]
    exact (received_iff ..).mpr h.2.2.2.1
  have lim : limit d a.v.action ⟨0,0⟩ =
      Rest.room (Recovery.asOf d.sale t) a.v.action a.time := by
    rw [restLimit _ _ _ h _ rfl]
    simp only [Rest.room,Recovery.asOf,shown,Ledger.sale]
    rw [show d.rows.filter (fun e => e.time.through t) = seen d.rows t from rfl,
        visibleVolume _ _ _ _ le]
  have yes : notice d a t = true :=
    (notice_iff ..).mpr ⟨⟨z,g⟩,deal,key,who,toParty,le,fresh⟩
  rw [←used_iff,used,yes,effective,dir,sep]
  change (true && may d a.time a.v.declaration.what.who a.v.action a.amount) = true ↔
    (true && true && available (Recovery.asOf d.sale t) a.v.declaration.what.who
      a.v.action a.time false) = true
  rw [who] at base
  simp only [Bool.true_and,Rest.full,base,true_and,may,(read_iff ..).mpr h,
    Option.any,who,ground,late,all,lim,beq_self_eq_true,Bool.true_or,decide_eq_true_eq]
  rfl

theorem refusal_iff (d a p t f) (n : Notice d a t) (h : Facts d a.time ⟨0,0⟩)
    (all : a.amount = d.o.cash.units) (late : d.supplyDue.earlier a.time = true)
    (q : Target d a p t) :
    defend d .seller (some a) p t = some f ↔
    Fault.Refusal.examine d.sale a.v t (objection p a t) = some f := by
  have ev : (objection p a t).omission = Fault.Refusal.refusal d.sale a.v := q.2.2.2.1
  have le : (objection p a t).omission.event.through t = true := by
    rw [ev];exact n.2.2.2.2.2.1
  rw [ev] at le
  simp [defend_iff,Fault.Refusal.reason,q,q.2.2.2.2,ev,le,full _ _ _ n h all late]

def invaded (d : Ledger) (a : Act) (p : Petition) (t : Moment) :=
  (excess d a t).any fun n => p.unit.any fun i => decide (a.amount < i+n)

def Invaded (d : Ledger) (a : Act) (p : Petition) (t : Moment) :=
  ∃ n, Over d a t n ∧ ∃ i, p.unit = some i ∧ a.amount < i+n

theorem invaded_iff (d a p t) : invaded d a p t = true ↔ Invaded d a p t := by
  cases g : excess d a t <;> cases j : p.unit <;>
    simp [invaded,Invaded,←excess_iff,g,j,Option.any]

theorem earnedUnit (d a p t) (h : Target d a p t) (k : Invaded d a p t) :
    ∃ z i, Facts d a.time z ∧ p.unit = some i ∧
      room d z < i ∧ i ≤ a.amount ∧ i - room d z ≤ earned d z := by
  obtain ⟨n,⟨_,z,g,_,_,le,eq⟩,i,u,r⟩ := k
  have l := (h.2.2.1 i u).2
  exact ⟨z,i,g,u,by omega,l,by omega⟩




def route (d : Ledger) (s : Side) (c : Option Act) (p : Petition) (t : Moment) :=
  match p.origin with
  | .principal => false
  | .independent => true
  | .act a => s == Side.seller && c == some a && target d a p t && invaded d a p t

def Basis (d : Ledger) (s : Side) (c : Option Act) (p : Petition) (t : Moment) :=
  p.origin = .independent ∨
    s = .seller ∧ ∃ a, c = some a ∧ Target d a p t ∧ Invaded d a p t

theorem route_iff (d s c p t) : route d s c p t = true ↔ Basis d s c p t := by
  cases c <;> cases h : p.origin <;>
    simp [route,Basis,h,Target,target_iff,invaded_iff,and_assoc]
  intro _
  constructor <;> rintro ⟨e,g⟩ <;> cases e <;> exact ⟨rfl,g⟩

theorem exclusive (d s c p t) (h : Protected d s c p t) : ¬ Basis d s c p t := by
  obtain ⟨_,a,rfl,⟨u,_⟩,j⟩ := h
  rintro (q | ⟨_,w,e,_,n,k,_⟩)
  · rw [u] at q; contradiction
  · cases e; exact beyond _ _ _ _ k j

def status (d : Ledger) (s : Side) (c : Option Act) (p : Petition) (t : Moment) :=
  if (defend d s c p t).isSome then some Fault.Result.lawful
  else if route d s c p t && missed d s p.f t && separate d p.x && relevant p.f.breach t p.x
    then some (Fault.resolve .business .text p.f t)
  else none

def Assessment (d : Ledger) (s : Side) (c : Option Act) (p : Petition) (t : Moment)
    (v : Fault.Result) :=
  (Protected d s c p t ∧ v = .lawful) ∨
  (Basis d s c p t ∧ Missed d s p.f t ∧ Separate d p.x ∧ Interest p.f.breach t p.x ∧
    v = Fault.resolve .business .text p.f t)

theorem status_iff (d s c p t v) : status d s c p t = some v ↔ Assessment d s c p t v := by
  by_cases h : Protected d s c p t
  · simp [status,Assessment,protected_iff,h,exclusive _ _ _ _ _ h]
    exact eq_comm
  · simp [status,Assessment,protected_iff,h,route_iff,missed_iff,separate_iff,relevant_iff,
      and_assoc]
    intros; exact eq_comm



def special (u : Attachment) (d : Ledger) (s : Side) (c : Option Act) (p : Petition)
    (t : Moment) :=
  s == Side.buyer && c.any fun a =>
    p.f.breach.event.through a.time && used d a t && (u == Attachment.both || a.v.action == Remedy.abandon)

def Special (u : Attachment) (d : Ledger) (s : Side) (c : Option Act) (p : Petition)
    (t : Moment) :=
  s = .buyer ∧ ∃ a, c = some a ∧ p.f.breach.event.through a.time = true ∧
    Lawful d a t ∧ (u = .both ∨ a.v.action = .abandon)

theorem special_iff (u d s c p t) : special u d s c p t = true ↔ Special u d s c p t := by
  cases c <;> simp [special,Special,Option.any,used_iff,and_assoc]

abbrev Award := Bond × Account × Bool

def grant (u : Attachment) (d : Ledger) (s : Side) (c : Option Act) (p : Petition)
    (t : Moment) : Option Award :=
  if route d s c p t then
    (general d s p.f p.x t).map fun z => (z.1,z.2,special u d s c p t)
  else none

def Justified (u : Attachment) (d : Ledger) (s : Side) (c : Option Act) (p : Petition)
    (t : Moment) (b : Bond) (r : Account) (m : Bool) :=
  Basis d s c p t ∧ Entitled d s p.f p.x t b r ∧ (Special u d s c p t ↔ m = true)

theorem grant_iff (u d s c p t b r m) :
    grant u d s c p t = some (b,r,m) ↔ Justified u d s c p t b r m := by
  have w : special u d s c p t = m ↔ (Special u d s c p t ↔ m = true) := by
    rw [Bool.eq_iff_iff,special_iff]
  simp only [Justified,←route_iff,←general_iff,←w]
  cases routeEq : route d s c p t <;> cases j : general d s p.f p.x t <;>
    simp [grant,routeEq,j,and_assoc]
  rename_i val
  cases val; simp [and_assoc]

theorem denial (u d s c p t) (h : Protected d s c p t) :
    status d s c p t = some .lawful ∧ grant u d s c p t = none := by
  exact ⟨(status_iff ..).mpr (.inl ⟨h,rfl⟩),by
    simp [grant,route_iff,exclusive _ _ _ _ _ h]⟩

theorem grounds_iff (u d a p t b r m) (n : Notice d a t) (h : Facts d a.time ⟨0,0⟩)
    (all : a.amount = d.o.cash.units) (late : d.supplyDue.earlier a.time = true)
    (q : p.origin = .independent) (miss : Missed d .buyer p.f t) (k : Separate d p.x)
    (empty : Received d.o.lot p.f.breach.event d.rows 0) :
    grant u d .buyer (some a) p t = some (b,r,m) ↔
    Recovery.grounds u d.sale p.f p.x a.v t = some (b,r,m) := by
  have g : Recovery.compensation d.sale p.f p.x t = some (b,r) ↔
      Entitled d .buyer p.f p.x t b r := by
    rw [←general_iff,←show face d .buyer = d.sale from rfl,
        recovery_iff _ _ _ _ _ _ _ miss k]
    exact and_iff_right empty
  simp [grant_iff,Justified,Basis,q,Special,full _ _ _ n h all late,Recovery.one,g,Act.time]



structure Draw where
  ordinary : Nat
  additional : Nat
  invasion : Nat
  deriving DecidableEq, Repr

def collect (u d s c p t) (w : Draw) :=
  (grant u d s c p t).any fun z =>
    (w.additional == 0 || z.2.2) &&
    (w.invasion == 0 || (s == Side.seller && c.any (fun a => p.origin == .act a))) &&
    decide (0 < w.ordinary + w.additional + w.invasion ∧
      w.ordinary + w.additional + w.invasion ≤ z.2.1.openAmount)

theorem collect_iff (u d s c p t w) : collect u d s c p t w = true ↔
    ∃ b r m, Justified u d s c p t b r m ∧ (w.additional = 0 ∨ m = true) ∧
    (w.invasion = 0 ∨ s = .seller ∧ ∃ a, c = some a ∧ p.origin = .act a) ∧
    0 < w.ordinary + w.additional + w.invasion ∧
    w.ordinary + w.additional + w.invasion ≤ r.openAmount := by
  simp only [←grant_iff]
  cases h : grant u d s c p t with
  | none => simp [collect,h,Option.any]
  | some z =>
    obtain ⟨b,r,m⟩ := z
    cases c <;> simp [collect,h,Option.any,and_assoc]

theorem once (u d s c p t w) (ok : collect u d s c p t w = true) :
    ∃ b r, Entitled d s p.f p.x t b r ∧
      r.credited + w.ordinary + w.additional + w.invasion ≤ p.x.units := by
  obtain ⟨b,r,_,⟨_,g,_⟩,_,_,_,k⟩ := (collect_iff ..).mp ok
  have l := (residual _ _ _ _ _ _ _ g).2.2.2.2.2.2
  exact ⟨b,r,g,by omega⟩

abbrev Answer := Option Fault.Result × Option Award

def answer (u : Attachment) (d : Ledger) (s : Side) (c : Option Act) (p : Petition) (t : Moment) : Answer := (status d s c p t,grant u d s c p t)

def Correct (u d s c p t) (ans : Answer) :=
  (∀ v, ans.1 = some v ↔ Assessment d s c p t v) ∧
  (∀ b r m, ans.2 = some (b,r,m) ↔ Justified u d s c p t b r m)

theorem option_ext {α : Type} (x y : Option α) (h : ∀ z, x = some z ↔ y = some z) :
    x = y := by
  cases x with
  | some z => exact ((h z).mp rfl).symm
  | none =>
    cases y with
    | none => rfl
    | some z => exact (h z).mpr rfl

theorem answer_iff (u d s c p t ans) : answer u d s c p t = ans ↔ Correct u d s c p t ans := by
  constructor
  · rintro rfl
    exact ⟨fun _ => status_iff ..,fun _ _ _ => grant_iff ..⟩
  · rintro ⟨j,k⟩
    apply Prod.ext
    · exact option_ext _ _ fun v => (status_iff ..).trans (j v).symm
    · apply option_ext
      rintro ⟨b,r,m⟩
      exact (grant_iff ..).trans (k b r m).symm



def hearing (u : Attachment) (d : Ledger) (c : Option Act) (buyer seller : Petition) (t : Moment) :=
  if buyer.x.id == seller.x.id || !(read d t).isSome then none
  else some (answer u d .buyer c buyer t,answer u d .seller c seller t)

theorem both_iff (u d c buyer seller t x y) :
    hearing u d c buyer seller t = some (x,y) ↔
    buyer.x.id ≠ seller.x.id ∧ (∃ z, Facts d t z) ∧
    Correct u d .buyer c buyer t x ∧ Correct u d .seller c seller t y := by
  by_cases q : buyer.x.id = seller.x.id <;> cases h : read d t <;> simp [q,hearing,h,←read_iff,←answer_iff,and_assoc]


theorem earnedSafe (d a t e) (ok : effect d a t = some e) :
    ∃ z, Facts d a.time z ∧ earned d z ≤ e.kept ∧
      (e.kept = earned d z ↔ a.amount = room d z) := by
  obtain ⟨⟨_,w,g,_,_,_,p,q,_⟩,z,h,k,_⟩ := (effect_iff ..).mp ok
  have same : w = z := Option.some.inj (((read_iff ..).mpr g).symm.trans ((read_iff ..).mpr h))
  subst w
  have l := (splitPrice _ _ _ h).2.1
  have bound : a.amount ≤ room d z := by
    obtain ⟨m,v⟩ := parts _ _ _ _ (batch _ _ _ h)
    change acceptedValue d.o z + a.amount ≤ d.o.cash.units at q
    unfold room
    omega
  exact ⟨z,h,by omega,by omega⟩



theorem oneAccount (u v d s c p q t b r m b' r' m')
    (key : p.x.id = q.x.id) (size : p.x.units = q.x.units)
    (g : grant u d s c p t = some (b,r,m))
    (h : grant v d s c q t = some (b',r',m')) :
    b = b' ∧ r = r' := by
  obtain ⟨a,sep,_,i,_,rfl,_,bal⟩ := ((grant_iff ..).mp g).2.1
  obtain ⟨a',sep',_,i',_,rfl,_,bal'⟩ := ((grant_iff ..).mp h).2.1
  have cur : p.x.currency = q.x.currency := by
    exact Object.money.inj (sep.2.2.symm.trans sep'.2.2)
  have eq : newDuty p.f.breach p.x = newDuty q.f.breach q.x := by
    simp only [newDuty,i.2.2.1,i'.2.2.1,a.2.1,a'.2.1,key,size,cur]
  rw [←balance_iff] at bal bal'
  rw [eq] at bal
  exact ⟨eq,bal.symm.trans bal'⟩




structure Report where
  totalsAtAct : Totals
  unpaidEarned : Nat
  canSuspend : Bool
  canRefuse : Bool
  actual : Option Effect
  over : Option Nat
  buyer : Answer
  seller : Answer
  deriving DecidableEq, Repr

def evaluate (u : Attachment) (d : Ledger) (a : Act) (p q : Petition) (t : Moment) :
    Option Report := do
  if !a.time.through t then none else
  let z ← read d a.time
  let answers ← hearing u d (some a) p q t
  let ask := may d a.time a.v.declaration.what.who
  some ⟨z,earned d z,ask .suspend a.amount,ask .abandon a.amount,
    effect d a t,excess d a t,answers.1,answers.2⟩

def Describes (u : Attachment) (d : Ledger) (a : Act) (p q : Petition) (t : Moment) (y : Report) :=
  let z := y.totalsAtAct
  let who := a.v.declaration.what.who
  a.time.through t = true ∧ Facts d a.time z ∧
  y.unpaidEarned + min z.paid (z.taken*d.o.unitPrice) = z.taken*d.o.unitPrice ∧
  (Right d a.time who .suspend a.amount ↔ y.canSuspend = true) ∧
  (Right d a.time who .abandon a.amount ↔ y.canRefuse = true) ∧
  (∀ e, y.actual = some e ↔ Lawful d a t ∧ z.paid + e.kept + a.amount = d.o.cash.units ∧
    (a.v.action = .suspend ∧ e.postponed = a.amount ∧ e.extinguished = 0 ∨
     a.v.action = .abandon ∧ e.postponed = 0 ∧ e.extinguished = a.amount)) ∧
  (∀ n, y.over = some n ↔ Over d a t n) ∧
  p.x.id ≠ q.x.id ∧ (∃ w, Facts d t w) ∧
  Correct u d .buyer (some a) p t y.buyer ∧ Correct u d .seller (some a) q t y.seller

theorem evaluate_iff (u d a p q t y) : evaluate u d a p q t = some y ↔ Describes u d a p q t y := by
  obtain ⟨z,n,l,r,k,m,b,s⟩ := y
  have core : evaluate u d a p q t = some ⟨z,n,l,r,k,m,b,s⟩ ↔
      a.time.through t = true ∧ read d a.time = some z ∧ earned d z = n ∧
      may d a.time a.v.declaration.what.who .suspend a.amount = l ∧
      may d a.time a.v.declaration.what.who .abandon a.amount = r ∧
      effect d a t = k ∧ excess d a t = m ∧ hearing u d (some a) p q t = some (b,s) := by
    cases h : a.time.through t <;> cases i : read d a.time <;>
      cases j : hearing u d (some a) p q t <;> simp [evaluate,h,i,j,bind,Option.bind,and_assoc]
    rename_i x w
    cases w
    simp [and_assoc]
    intro eq
    cases eq
    intros; rfl
  rw [core]
  have money : earned d z = n ↔ n + min z.paid (z.taken*d.o.unitPrice) = z.taken*d.o.unitPrice := by
    unfold earned acceptedValue
    omega
  have ext {α : Type} (x y : Option α) : x = y ↔ ∀ e, y = some e ↔ x = some e :=
    ⟨by rintro rfl e; rfl,fun h => (option_ext _ _ h).symm⟩
  cases h : read d a.time with
  | none => simp [Describes,←read_iff,h]
  | some w =>
    by_cases v : w = z
    · subst w
      rw [money,Bool.eq_iff_iff (b:=l),Bool.eq_iff_iff (b:=r),ext (effect d a t),ext (excess d a t),both_iff]
      simp [Describes,may_iff,effect_iff,excess_iff,←read_iff,h]
    · simp [Describes,←read_iff,h,v]

end Dogma.PartialExchange
