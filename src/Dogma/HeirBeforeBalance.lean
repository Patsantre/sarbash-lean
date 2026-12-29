import Dogma.HeirBeforeSuccession




set_option autoImplicit false
namespace Dogma.Personal.Transfer.Heirs.HeirBefore
open Promise HeirPortion


structure Four where
  k : Nat
  p : Nat
  k₂ : Nat
  p₂ : Nat
  deriving Repr, DecidableEq

def Four.sum (x : Four) := x.k + x.p + x.k₂ + x.p₂
def Four.less (x y : Four) := x.k ≤ y.k ∧ x.p ≤ y.p ∧ x.k₂ ≤ y.k₂ ∧ x.p₂ ≤ y.p₂
instance (x y) : Decidable (Four.less x y) := by unfold Four.less; infer_instance

def Four.net (x y : Four) : Four := ⟨x.k-y.k,x.p-y.p,x.k₂-y.k₂,x.p₂-y.p₂⟩

def Four.split (x got left : Four) :=
  got.k + left.k = x.k ∧ got.p + left.p = x.p ∧
  got.k₂ + left.k₂ = x.k₂ ∧ got.p₂ + left.p₂ = x.p₂

theorem net_iff (x got left : Four) :
    got.less x ∧ left = x.net got ↔ x.split got left := by
  cases left
  simp only [Four.net,Four.mk.injEq,Four.split,Four.less]
  omega

def gross (s : Ticket) (z : Transfer.Result) : Four :=
  let h := s.a.h
  ⟨z.held,History.acquired h z,
    (h.second.map fun b => (balanceAt s.a (History.prior h) b).due).getD 0,
    if h.second.isSome then (History.prior h).other else 0⟩

def serving (r : Survey) (b : History.Line) (recipient : Person) : Bond :=
  {b.source.debt with debtor := r.row.grant.heir, creditor := recipient}

def paid (s : Ticket) (r : Survey) (xs : List (Item Delivery)) : Four :=
  let vol := fun b p => volume (serving r b p) r.asOf xs
  let h := s.a.h
  ⟨vol h.main (lender s),vol h.main (payer s),
   (h.second.map fun b => vol b (lender s)).getD 0,
   (h.second.map fun b => vol b (payer s)).getD 0⟩

def Paid (s : Ticket) (r : Survey) (xs : List (Item Delivery)) (x : Four) :=
  let h := s.a.h
  let got := fun b p => Received (serving r b p) r.asOf xs
  got h.main (lender s) x.k ∧ got h.main (payer s) x.p ∧
  match h.second with
  | none => x.k₂ = 0 ∧ x.p₂ = 0
  | some b => got b (lender s) x.k₂ ∧ got b (payer s) x.p₂

theorem paid_iff (s r xs x) : x = paid s r xs ↔ Paid s r xs x := by
  cases x
  cases hi : s.a.h.second <;>
    simp [paid,Paid,hi,← received_iff,eq_comm]

def matchesLine (s : Ticket) (r : Survey) (e : Item Delivery) (b : History.Line) :=
  (serving r b (lender s)).direct e || (serving r b (payer s)).direct e

def Matches (s : Ticket) (r : Survey) (e : Item Delivery) (b : History.Line) :=
  Qualifies (serving r b (lender s)) e ∨ Qualifies (serving r b (payer s)) e

def history (s : Ticket) := s.a.h.direct ++ s.a.otherD ++ History.cash s.a.h ++ [s.pay]

def checkCash (s : Ticket) (r : Survey) (xs : List (Item Delivery)) :=
  Trace.ordered xs && EventKeys.disjoint (history s) xs &&
  xs.all (fun e => s.pay.time.earlier e.time && r.row.grant.date.through e.time &&
    e.time.through r.asOf &&
    (matchesLine s r e s.a.h.main || s.a.h.second.any (matchesLine s r e)))

def Cash (s : Ticket) (r : Survey) (xs : List (Item Delivery)) :=
  Trace.Admissible xs ∧ (∀ d ∈ history s, ∀ e ∈ xs, d.uid ≠ e.uid) ∧
  ∀ e ∈ xs, s.pay.time.earlier e.time = true ∧ r.row.grant.date.through e.time = true ∧
    e.time.through r.asOf = true ∧
    (Matches s r e s.a.h.main ∨ ∃ b, s.a.h.second = some b ∧ Matches s r e b)

theorem cash_iff (s r xs) : checkCash s r xs = true ↔ Cash s r xs := by
  cases h : s.a.h.second <;>
    simp [checkCash,Cash,h,Trace.ordered_iff,EventKeys.disjoint_iff,List.all_eq_true,
      Option.any,matchesLine,Matches,direct_iff,and_assoc]



def deposited (xs : List (Item Delivery)) := Portfolio.total (xs.map fun e => e.what.units)

structure Report where
  balance : Routes.Tape.Balance
  title : Transfer.Result
  passage : Passage
  received : Four
  left : Four
  room : Nat
  deriving Repr, DecidableEq

def read (s : Ticket) (r : Survey) (xs : List (Item Delivery)) : Option Report := do
  let (w,z) ← transfer s
  let m := paid s r xs
  if certified s r && checkCash s r xs && m.sum == deposited xs &&
      decide (m.less (gross s z) ∧ m.sum ≤ usable r.row) then
    let u ← follow s r z.successor z.date
    some ⟨w,z,u,m,(gross s z).net m,usable r.row - m.sum⟩
  else none



def Describes (s : Ticket) (r : Survey) (xs : List (Item Delivery)) (y : Report) :=
  let h := s.a.h
  let q := min (History.maximum h) s.pay.what.units
  Facts s ∧ Certified s r ∧ Cash s r xs ∧
  y.balance = ⟨⟨due s.a-q,History.maximum h-q⟩,0,s.pay.what.units-q⟩ ∧
  y.title = ⟨due s.a-q,{h.main.source.debt with creditor := payer s, units := q},
    h.main.terms,s.pay.time⟩ ∧
  y.passage = course s r y.title.successor y.title.date ∧
  Paid s r xs y.received ∧ y.received.sum = deposited xs ∧
  (gross s y.title).split y.received y.left ∧
  r.row.grant.consumed + y.received.sum + y.room = r.total

private theorem pass (s r w z) (a : transfer s = some (w,z)) (c : Certified s r) :
    follow s r z.successor z.date = some (course s r z.successor z.date) := by
  obtain ⟨dk,dp,_⟩ := parties _ _ _ _ a c
  obtain ⟨_,_,_,_,_,_,b,_,_,p,_⟩ := endpoints _ _ _ a
  exact (follows _ _ _ _ c (by rw [b];exact c.main.2.2.1) p dk
    (by rw [b];exact dp) (by rw [b];exact c.distinct)).2

theorem read_iff (s r xs y) : read s r xs = some y ↔ Describes s r xs y := by
  have guardOK (z) :
      (certified s r && checkCash s r xs && (paid s r xs).sum == deposited xs &&
        decide ((paid s r xs).less (gross s z) ∧ (paid s r xs).sum ≤ usable r.row)) = true ↔
      Certified s r ∧ Cash s r xs ∧ (paid s r xs).sum = deposited xs ∧
      (paid s r xs).less (gross s z) ∧ (paid s r xs).sum ≤ usable r.row := by
    simp only [Bool.and_eq_true,certified_iff,cash_iff,beq_iff_eq,decide_eq_true_eq,and_assoc]
  constructor
  · intro h
    cases a : transfer s with
    | none => simp [read,a] at h
    | some pair =>
      obtain ⟨w,z⟩ := pair
      have val := (transfer_iff ..).mp a
      simp only [read,a,Bind.bind,Option.bind] at h
      split at h
      · rename_i ok
        obtain ⟨c,b,sum,small,le⟩ := (guardOK z).mp ok
        rw [pass _ _ _ _ a c] at h
        cases h
        refine ⟨val.1,c,b,val.2.1,val.2.2,rfl,(paid_iff ..).mp rfl,sum,
          (net_iff ..).mp ⟨small,rfl⟩,?_⟩
        change r.row.grant.consumed + (paid s r xs).sum + (usable r.row-(paid s r xs).sum) = _
        have bound := c.accepts.2.2.2.2.2.2.2.2.2
        rw [← c.total]
        unfold usable at *
        omega
      cases h
  cases y with
  | mk w z u m left free =>
    simp only [Describes]
    rintro ⟨f,c,b,wv,zv,rfl,v,sum,split,cap⟩
    have a : transfer s = some (w,z) := (transfer_iff ..).mpr ⟨f,wv,zv⟩
    have id : m = paid s r xs := (paid_iff ..).mpr v
    subst m
    obtain ⟨small,eq⟩ := (net_iff ..).mpr split
    change r.row.grant.consumed + (paid s r xs).sum + free = r.total at cap
    rw [← c.total] at cap
    have le : (paid s r xs).sum ≤ usable r.row := by unfold usable; omega
    have room : free = usable r.row - (paid s r xs).sum := by unfold usable; omega
    have good := (guardOK z).mpr ⟨c,b,sum,small,le⟩
    change left = (gross s z).net (paid s r xs) at eq
    simp only [read,a,Bind.bind,Option.bind,good,if_true,pass _ _ _ _ a c,room,eq]

def allow (y : Report) (x : Four) : Bool := decide (x.less y.left ∧ x.sum ≤ y.room)



theorem allow_iff (s r xs y x) (ok : read s r xs = some y) :
    let g := gross s y.title
    allow y x = true ↔
      y.received.k + x.k ≤ g.k ∧ y.received.p + x.p ≤ g.p ∧
      y.received.k₂ + x.k₂ ≤ g.k₂ ∧ y.received.p₂ + x.p₂ ≤ g.p₂ ∧
      r.row.grant.consumed + deposited xs + x.sum ≤ r.total := by
  obtain ⟨_,_,_,_,_,_,_,sum,split,cap⟩ := (read_iff ..).mp ok
  simp only [allow,decide_eq_true_eq,Four.less,Four.split] at *
  omega

theorem cover_iff (y) : allow y y.left = true ↔ y.left.sum ≤ y.room := by
  simp [allow,Four.less]

theorem surety_iff (y : Report) (n : Nat) :
    (∃ a b, allow y ⟨0,a,0,b⟩ = true ∧ a+b = n) ↔
      n ≤ min (y.left.p+y.left.p₂) y.room := by
  simp only [allow,decide_eq_true_eq,Four.less,Four.sum]
  constructor
  · rintro ⟨a,b,ok,eq⟩; omega
  intro h
  exact ⟨min n y.left.p,n-y.left.p,by omega⟩

theorem one_iff (y : Report) (n : Nat) :
    allow y ⟨0,n,0,0⟩ = true ↔ n ≤ min y.left.p y.room := by
  simp [allow,Four.less,Four.sum,Nat.le_min]

def face (s : Ticket) := s.a.h.main.source.debt.units +
  (s.a.h.second.map fun b => b.source.debt.units).getD 0
def byDebtor (s : Ticket) := History.fromDebtor s.a.h + (s.a.h.second.map (paidD s.a)).getD 0

theorem stock (s w z) (ok : transfer s = some (w,z)) :
    byDebtor s + (gross s z).sum = face s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,_⟩ := endpoints _ _ _ ok
  have v := ((process_iff ..).mp ok).1.second
  cases l : s.a.h.second with
  | none =>
    simp only [byDebtor,gross,face,Four.sum,l,Option.map,Option.getD,Option.isSome,Bool.false_eq_true,if_false]
    omega
  | some b =>
    rw [Partner,l] at v
    have d := due_second s.a (History.prior s.a.h) b v.2.1.1
    simp only [byDebtor,gross,face,Four.sum,l,Option.map,Option.getD,Option.isSome,if_true]
    omega




theorem conserved (s r xs y) (ok : read s r xs = some y) :
    transfer s = some (y.balance,y.title) ∧ path s r = some y.passage ∧
    byDebtor s + deposited xs + y.left.sum = face s ∧
    r.row.grant.consumed + deposited xs + y.room = r.total ∧
    (allow y y.left = true ↔ face s + r.row.grant.consumed ≤ byDebtor s + r.total) := by
  obtain ⟨f,c,_,w,z,v,_,sum,split,cap⟩ := (read_iff ..).mp ok
  have run : transfer s = some (y.balance,y.title) := (transfer_iff ..).mpr ⟨f,w,z⟩
  have total := stock _ _ _ run
  refine ⟨run,(path_iff ..).mpr ⟨f,c,?_⟩,?_⟩
  · rw [v,z]
  rw [cover_iff]
  simp only [Four.split,Four.sum] at sum total split cap ⊢
  omega



def inventory (s : Ticket) (r : Survey) : File :=
  ⟨event s,s.shape,[r.row],r.complete,r.total⟩
theorem joint (s r xs y x b) (ok : read s r xs = some y) (l : s.a.h.second = some b) :
    allow y x = true ↔
      JointRoom s.a b y.title (inventory s r)
        (y.received.k+x.k) (y.received.p+x.p) (y.received.k₂+x.k₂) (y.received.p₂+x.p₂) := by
  obtain ⟨_,c,_,_,_,_,_,sum,_,_⟩ := (read_iff ..).mp ok
  have rule := allow_iff s r xs y x ok
  dsimp only at rule
  rw [rule,joint_iff,← sum,← c.total]
  have bound := c.accepts.2.2.2.2.2.2.2.2.2
  simp only [gross,l,Option.map,Option.getD,Option.isSome,if_true,
    estate,limits,inventory,List.map,Portfolio.total,usable,Four.sum]
  omega



def redate (s : Ticket) (d : Moment) : Ticket :=
  let h := s.a.h
  {s with a := {s.a with h := {h with
    notice := {h.notice with event := {h.notice.event with happened := d}}}}}



theorem sameMoney (s r xs y d y') (ok : read s r xs = some y)
    (ok' : read (redate s d) r xs = some y') :
    y.balance = y'.balance ∧ y.title = y'.title ∧
    y.passage.current = y'.passage.current ∧ y.passage.initialLimit = y'.passage.initialLimit ∧
    y.received = y'.received ∧ y.left = y'.left ∧ y.room = y'.room ∧
    ∀ x, allow y x = allow y' x := by
  obtain ⟨_,_,_,w,z,p,m,_,l,c⟩ := (read_iff ..).mp ok
  obtain ⟨_,_,_,w',z',p',m',_,l',c'⟩ := (read_iff ..).mp ok'
  have bw := w.trans w'.symm
  have tz := z.trans z'.symm
  have mg : y.received = y'.received :=
    ((paid_iff ..).mpr m).trans ((paid_iff ..).mpr m').symm
  have lg : y.left = y'.left := by
    have n := ((net_iff ..).mpr l).2
    rw [n,tz,mg]
    exact ((net_iff ..).mpr l').2.symm
  have eq : y.room = y'.room := by rw [mg] at c; omega
  refine ⟨bw,tz,?_,?_,mg,lg,eq,?_⟩
  · rw [p,p',tz];rfl
  · rw [p,p',tz];rfl
  intro x
  simp only [allow,lg,eq]

private theorem distribute (s : Ticket) (r : Survey) (b : History.Line) (e : Item Delivery) (xs : List (Item Delivery)) (inTime : e.time.through r.asOf = true)
    (different : lender s ≠ payer s) :
    let v := fun p => volume (serving r b p) r.asOf
    v (lender s) (e::xs) + v (payer s) (e::xs) =
      (if matchesLine s r e b then e.what.units else 0) +
        (v (lender s) xs + v (payer s) xs) := by
  have only : Qualifies (serving r b (lender s)) e → ¬ Qualifies (serving r b (payer s)) e := by
    intro l p
    exact different (l.2.2.1.2.1.trans p.2.2.1.2.1.symm)
  cases a : (serving r b (lender s)).direct e <;> cases d : (serving r b (payer s)).direct e <;>
    simp [matchesLine,a,d,volume,inTime] <;> first | omega |
      exact False.elim (only ((direct_iff ..).mp a) ((direct_iff ..).mp d))



theorem once (s r w z xs) (ok : transfer s = some (w,z)) (c : Certified s r)
    (cash : Cash s r xs) : (paid s r xs).sum = deposited xs := by
  have diff := (parties _ _ _ _ ok c).2.2
  have comp := ((process_iff ..).mp ok).1.second
  have docs := cash.2.2
  clear cash
  induction xs with
  | nil => cases h : s.a.h.second <;> simp [Four.sum,paid,h,deposited,volume,Portfolio.total]
  | cons e xs ih =>
    obtain ⟨_,_,time,line⟩ := docs e (List.mem_cons_self ..)
    have tail := ih (fun d m => docs d (List.mem_cons_of_mem _ m))
    have eq (v) : matchesLine s r e v = true ↔ Matches s r e v := by simp [matchesLine,Matches,direct_iff]
    have first := distribute s r s.a.h.main e xs time diff
    cases l : s.a.h.second with
    | none =>
      have h : Matches s r e s.a.h.main := by simpa [l] using line
      simp only [Four.sum,paid,l,Option.map,Option.getD,deposited,List.map,Portfolio.total] at tail ⊢
      simp only [eq,h,if_true] at first
      omega
    | some b =>
      rw [Partner,l] at comp
      have apart := comp.2.1.1
      have excl : Matches s r e s.a.h.main → ¬ Matches s r e b := by
        have key (v) (yes : Matches s r e v) : e.what.forKey = v.source.debt.key :=
          yes.elim (fun h => h.2.1) (fun h => h.2.1)
        exact fun i j => apart ((key _ j).symm.trans (key _ i))
      have second := distribute s r b e xs time diff
      have or : Matches s r e s.a.h.main ∨ Matches s r e b := by simpa [l] using line
      simp only [Four.sum,paid,l,Option.map,Option.getD,deposited,List.map,Portfolio.total] at tail ⊢
      rcases or with h | h
      · simp only [eq,h,excl h,if_true,if_false] at first second
        omega
      have no : ¬ Matches s r e s.a.h.main := fun m => excl m h
      simp only [eq,h,no,if_true,if_false] at first second
      omega




def Prior (h : History.Input) (d : Moment) :=
  h.main.source.born.earlier d = true ∧ h.cover.signed.earlier d = true ∧
  ∀ e ∈ h.direct, e.time.earlier d = true

def Calendar (s : Ticket) (r : Survey) (d : Moment) :=
  Prior s.a.h d ∧ (∀ b, s.a.h.second = some b → Prior (other s.a b) d) ∧
  d.through s.a.h.notice.learned = true ∧ d.earlier r.row.grant.date = true ∧
  ∀ e ∈ s.pay :: History.cash s.a.h, e.time ≠ d

theorem calendar (s r) (b : Book s.a) (c : Certified s r) :
    Calendar s r (event s).happened := by
  refine ⟨⟨c.main.1,c.main.2.1,fun e m => (b.first.2.2.2.2.2 e m).2⟩,?_,
    c.reported,c.accepts.2.2.2.1,c.strict⟩
  intro line sel
  have partner := b.second
  rw [Partner,sel] at partner
  have rel := c.otherLine _ sel
  exact ⟨rel.1,rel.2.1,fun e m => (partner.1.2.2.2.2.2 e m).2⟩

private theorem reviseSource (h : History.Input) (n : Promise.Death.Notice)
    (v : Source h) (t : Prior h n.event.happened) : Source {h with notice := n} := by
  obtain ⟨a,b,c,d,e,f⟩ := v
  exact ⟨a,b,c,d,e,fun p m => ⟨(f p m).1,t.2.2 _ m⟩⟩

theorem revised (s r d) (v : Book s.a) (c : Certified s r) (u : Calendar s r d) :
    Book (redate s d).a ∧ Certified (redate s d) r := by
  obtain ⟨first,otherLine,report,grant,sep⟩ := u
  let n := (redate s d).a.h.notice
  constructor
  · refine ⟨v.start,reviseSource _ n v.first first,?_,v.ordered,v.distinct,
      v.originals,v.steps,v.funded,v.spent⟩
    have sec := v.second
    cases l : s.a.h.second with
    | none =>
      rw [Partner,l] at sec
      rw [Partner,show (redate s d).a.h.second = none from l]
      exact sec
    | some line =>
      rw [Partner,l] at sec
      rw [Partner,show (redate s d).a.h.second = some line from l]
      exact ⟨reviseSource _ n sec.1 (otherLine _ l),sec.2⟩
  refine ⟨c.observed,c.proof,report,c.seen,⟨first.1,first.2.1,c.main.2.2⟩,?_,
    c.ordinary,sep,?_,c.apart,c.distinct,c.full,c.inventory,c.value,c.total⟩
  · intro line l
    exact ⟨(otherLine _ l).1,(otherLine _ l).2.1,(c.otherLine _ l).2.2⟩
  obtain ⟨a,b,g,_,tail⟩ := c.accepts
  exact ⟨a,b,g,grant,tail⟩


theorem date_iff (s r xs y d) (ok : read s r xs = some y) :
    (∃ u, read (redate s d) r xs = some u) ↔ Calendar s r d := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨f,c,_⟩ := (read_iff ..).mp h
    exact calendar _ _ f.1 c
  intro dates
  obtain ⟨⟨v,t,g,win,pos,doc⟩,c,m,w,z,_,p,sum,l,cap⟩ := (read_iff ..).mp ok
  obtain ⟨b,a⟩ := revised _ _ _ v c dates
  let u := {y with passage := course (redate s d) r y.title.successor y.title.date}
  exact ⟨u,(read_iff ..).mpr ⟨⟨b,t,g,win,pos,doc⟩,a,m,w,z,rfl,p,sum,l,cap⟩⟩

end Dogma.Personal.Transfer.Heirs.HeirBefore
