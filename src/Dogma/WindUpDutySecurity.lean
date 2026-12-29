import Dogma.WindUpDuty




set_option autoImplicit false
namespace Dogma.Windup.Duty
open Security

variable {f : Sheet} {c s : Moment} {b : Bond} {e : Entry}

def assignedActs (f : Sheet) (c : Moment) (b : Bond) :=
  (visible f c).filter b.direct

theorem assigned_iff (f c b x) : x ∈ assignedActs f c b ↔
    x ∈ f.acts ∧ x.time.through c = true ∧ Qualifies b x := by
  simp [assignedActs,visible,List.mem_filter,direct_iff,and_assoc]

theorem sameKey {bs : List Bond} (k : Many.Distinct (bs.map Bond.key))
    {p q : Bond} (u : p ∈ bs) (v : q ∈ bs) (w : p.key = q.key) : p = q := by
  induction bs with
  | nil => cases u
  | cons d ds ih =>
    cases k with
    | cons no tail =>
      rcases List.mem_cons.mp u with rfl | up <;> rcases List.mem_cons.mp v with rfl | vq
      · rfl
      · exact False.elim (no (List.mem_map.mpr ⟨_,vq,w.symm⟩))
      · exact False.elim (no (List.mem_map.mpr ⟨_,up,w⟩))
      exact ih tail up vq

theorem attribution (a : Facts f c s) {x : Item Delivery} (u : x ∈ visible f c) :
    ∃ b ∈ f.debts, x ∈ assignedActs f c b ∧
      ∀ d ∈ f.debts, x ∈ assignedActs f c d → d = b := by
  obtain ⟨b,m,h⟩ := (a.proper x u).2.2
  refine ⟨b,m,List.mem_filter.mpr ⟨u,(direct_iff ..).mpr h⟩,?_⟩
  intro d n y
  have k := ((assigned_iff ..).mp y).2.2
  exact sameKey a.started.2.2.2.2.2.2.2.1 n m (k.2.1.symm.trans h.2.1)

theorem cash_eq (f c b) : cost (assignedActs f c b) = volume b c f.acts := by
  unfold cost assignedActs visible
  induction f.acts with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.time.through c <;> cases k : b.direct x <;>
      simp [List.filter,h,k,volume,ih]


def book (f : Sheet) (c : Moment) (b : Bond) (e : Entry) : Book :=
  ⟨b,e,assignedActs f c b⟩

theorem project (a : Facts f c s) (m : b ∈ f.debts) (endAt : closing f c = some e) :
    Record (book f c b e) ∧ e.entity = b.debtor ∧ Closed e c s ∧
    atClose (book f c b e) = balance b c f.acts := by
  obtain ⟨_,party,_,_,final,times⟩ := a.finish e endAt
  obtain ⟨role,sep,_⟩ := a.started.debt m
  have good (x) (h : x ∈ assignedActs f c b) :
      Qualifies b x ∧ x.time.earlier e.when = true :=
    ⟨((assigned_iff ..).mp h).2.2,(times x (List.mem_filter.mp h).1).1⟩
  have all (xs : List (Item Delivery))
      (ok : ∀ x ∈ xs, Qualifies b x ∧ x.time.earlier e.when = true) :
      Received b e.when xs (cost xs) := by
    induction xs with
    | nil => exact .start
    | cons x xs ih =>
      obtain ⟨r,t⟩ := ok x (by simp)
      exact .includeEvent (ih (fun y v => ok y (List.mem_cons_of_mem _ v)))
        (by simp [Moment.through,t]) r
  have v := (received_iff ..).mpr (all _ good)
  rw [cash_eq] at v
  refine ⟨⟨sep,Trace.ordered_subset a.order b.direct,good⟩,
    party.trans role.symm,final,?_⟩
  simp only [atClose,book,balance,v]

theorem writtenOff (a : Facts f c s) (m : b ∈ f.debts) (endAt : closing f c = some e) :
    writeOff (book f c b e) .debtor c s .yes = some (row f c b).gap := by
  obtain ⟨r,p,k,z⟩ := project a m endAt
  have debtor : (book f c b e).entry.entity =
      Mortal.party (book f c b e).obligation .debtor := p
  have closed : Closed (book f c b e).entry c s := k
  simp [writeOff,records,r,debtor,normal,closed,rest,z,row]



theorem oldBarrier (p : Order.Estate) (q : Book) (h : q ∈ p.claims)
    (short : (atClose q).credited < q.obligation.units) : Order.ready p = false := by
  exact Bool.eq_false_iff.mpr fun ok =>
    (Nat.ne_of_lt short) (Order.each _ _ ok h).2.2.2.1

theorem beforeVsOld (a : Started f c s) (o : closing f c = none)
    (empty : visible f c = []) (m : b ∈ f.debts) :
    inspect f c s b = some ⟨0,b.units,some b⟩ ∧
    ∀ p : Order.Estate, ∀ entry, book f c b entry ∈ p.claims → Order.ready p = false := by
  refine ⟨beforeFirst a o empty _ m,fun p entry h => oldBarrier p _ h ?_⟩
  simpa [book,assignedActs,empty,atClose,balance,settle,volume] using (a.debt m).2.2.2.2

structure File where
  surety : Personal.End.Bond
  suits : List Personal.End.Demand
  noSpecial : Evidence

def cover (f : Sheet) (c : Moment) (b : Bond) (u : File) (e : Entry) : Coverage :=
  ⟨book f c b e,b.key,u.surety,f.currency⟩



def horizon (f : Sheet) (c : Moment) := ((closing f c).map Entry.when).getD c

def backed (f : Sheet) (c : Moment) (b : Bond) (u : File) :=
  link (cover f c b u f.opening) && decide (0 < u.surety.cap) &&
    (horizon f c).through u.surety.closes

def Linked (f : Sheet) (c : Moment) (b : Bond) (u : File) :=
  let d := u.surety
  b.key = d.debt ∧ d.lender = b.creditor ∧ d.guarantor ≠ b.creditor ∧
    d.guarantor ≠ b.debtor ∧ d.warranty ≠ b.key ∧
    d.opens.through d.closes = true ∧ d.opens.through f.opening.when = true ∧
    0 < d.cap ∧ (horizon f c).through d.closes = true

theorem backed_iff (a : Facts f c s) (m : b ∈ f.debts) (u : File) :
    backed f c b u = true ↔ Linked f c b u := by
  obtain ⟨_,_,obj,act,_⟩ := a.started.debt m
  simp [backed,link,cover,book,Linked,act,obj,and_assoc]

variable {u : File}

theorem linkAtClose (a : Facts f c s) (m : b ∈ f.debts)
    (l : Linked f c b u) (endAt : closing f c = some e) :
    link (cover f c b u e) = true := by
  have op := l.2.2.2.2.2.2.1
  have before := (a.finish e endAt).2.2.2.1
  have t : u.surety.opens.through e.when = true := by
    simp only [Moment.before_iff,Moment.through_iff] at op before ⊢
    omega
  have k := ((backed_iff a m _).mpr l)
  simp only [backed,Bool.and_eq_true] at k
  have w := k.1.1
  simp only [link,cover,book,Bool.and_eq_true] at w ⊢
  exact ⟨w.1,t⟩

def installments (f : Sheet) (c : Moment) (b : Bond) :=
  (assignedActs f c b).map (fun x => x.what.units)



def stake (f : Sheet) (c : Moment) (b : Bond) (u : File) :=
  let k := min b.units u.surety.cap
  (Personal.Cash.series ⟨k,b.units-k⟩ (installments f c b)).secured

theorem stake_eq (f c b u) :
    stake f c b u = min u.surety.cap (row f c b).gap := by
  have sum : (installments f c b).foldr (fun n z => n+z) 0 = volume b c f.acts := by
    rw [← cash_eq]
    unfold installments cost
    induction assignedActs f c b with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [stake,Personal.Cash.cumulative,sum,(Personal.Cash.payment ..).1,
    row,balance,settle]
  omega

theorem purpose_iff (a : Facts f c s) (m : b ∈ f.debts) (l : Linked f c b u) :
    stake f c b u = 0 ↔ Received b c f.acts b.units := by
  have pos := l.2.2.2.2.2.2.2.1
  rw [stake_eq,← satisfaction_iff a m,Row.satisfied,beq_iff_eq]
  omega

theorem sameReceipts {g : Sheet} {t : Moment} (b : Bond) (u : File) {n : Nat}
    (x : Received b c f.acts n) (y : Received b t g.acts n) :
    (row f c b).gap = (row g t b).gap ∧ stake f c b u = stake g t b u := by
  rw [stake_eq,stake_eq]
  simp only [row,balance,settle,(received_iff ..).mpr x,(received_iff ..).mpr y,and_self]

end Dogma.Windup.Duty
