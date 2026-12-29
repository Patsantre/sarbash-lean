import Dogma.AccessoryTariffClause




set_option autoImplicit false

namespace Dogma.Personal.Transfer.AccessoryTariff
open HistoryBenefits
open HistoryBenefits.Delay (Earlier)
open Routes.Tape (Balance)

structure Allocation where
  total : Nat
  denominator : Nat
  surety : Nat
  creditor : Nat
  deriving DecidableEq, Repr

inductive Decision where
  | inactive
  | disputed
  | indivisible
  | shares (a : Allocation)
  deriving DecidableEq, Repr

def known (e : Evidence) := e=.yes ∨ e=.no
instance (e) : Decidable (known e) := by unfold known; infer_instance

def settled (d : File) (r : Evidence) : Bool :=
  d.operative==.yes && d.old.term.division != .unsettled &&
    decide (known r) && d.old.pleas.all (fun p => decide (known p.merits))

def Settled (d : File) (r : Evidence) :=
  d.operative=.yes ∧ d.old.term.division≠.unsettled ∧ known r ∧
    ∀ p ∈ d.old.pleas, known p.merits

theorem settled_iff (d r) : settled d r=true ↔ Settled d r := by
  simp [settled,Settled,List.all_eq_true,and_assoc]

def chargeable (d : File) (r : Evidence) :=
  r==.yes && d.old.pleas.all (fun p => p.merits==.no)

def Chargeable (d : File) (r : Evidence) :=
  r=.yes ∧ ∀ p ∈ d.old.pleas, p.merits=.no

theorem chargeable_iff (d r) : chargeable d r=true ↔ Chargeable d r := by
  simp [chargeable,Chargeable,List.all_eq_true]

def pool (t : Tariff) (d : File) (r : Evidence) (n : Nat) :=
  if chargeable d r then min (t n) d.old.term.cap else 0


def Amount (d : File) (r : Evidence) (n b : Nat) :=
  (Chargeable d r ∧ ∃ v, (n,v) ∈ d.old.term.rows ∧
    b≤v ∧ b≤d.old.term.cap ∧ (b=v ∨ b=d.old.term.cap)) ∨
  (¬ Chargeable d r ∧ b=0)

theorem pool_iff {t : Tariff} {d : File} {m n : Nat}
    (g : Graph t m d.old.term.rows) (le : n≤m) (r b) :
    pool t d r n=b ↔ Amount d r n b := by
  unfold pool
  split
  · next q =>
    have pos := (chargeable_iff ..).mp q
    simp [Amount,pos,g n,le]
    omega
  · next q =>
    have neg := mt (chargeable_iff ..).mpr q
    simp [Amount,neg,eq_comm]


def allocate (n x b : Nat) : Allocation := ⟨b,n,b*x,b*n-b*x⟩

def Portions (n x y : Nat) (a : Allocation) :=
  a.denominator=n ∧ a.surety=x*a.total ∧ a.creditor=y*a.total

theorem allocate_iff (n x y b : Nat) (sum : y+x=n) (a : Allocation) :
    allocate n x b=a ↔ b=a.total ∧ Portions n x y a := by
  have rest : b*n-b*x=y*b := by
    rw [←sum,Nat.mul_add,Nat.add_sub_cancel,Nat.mul_comm]
  cases a with
  | mk total den su cr =>
    simp only [allocate,Allocation.mk.injEq,Portions,rest]
    rw [Nat.mul_comm b x]
    constructor
    · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl,rfl⟩

def assess (t : Tariff) (d : File) (r : Evidence) (n x : Nat) : Decision :=
  if settled d r then
    if d.old.term.division=.indivisible then .indivisible
    else .shares (allocate n x (pool t d r n))
  else if d.operative=.no then .inactive else .disputed

def Reading (d : File) (r : Evidence) (n x y : Nat) : Decision → Prop
  | .inactive => d.operative=.no
  | .disputed => d.operative≠.no ∧ ¬ Settled d r
  | .indivisible => Settled d r ∧ d.old.term.division=.indivisible
  | .shares a => Settled d r ∧ d.old.term.division=.proportional ∧
      Amount d r n a.total ∧ Portions n x y a

theorem assess_iff {t : Tariff} {d : File} {m n x y : Nat}
    (g : Graph t m d.old.term.rows) (le : n≤m) (sum : y+x=n) (r o) :
    assess t d r n x=o ↔ Reading d r n x y o := by
  unfold assess
  by_cases ok : settled d r=true
  · have ready := (settled_iff ..).mp ok
    have yes := ready.1
    have div := ready.2.1
    cases k : d.old.term.division with
    | unsettled => exact (div k).elim
    | proportional | indivisible =>
      cases o <;> simp [Reading,ok,k,yes,ready]
      all_goals rw [allocate_iff _ _ _ _ sum,pool_iff g le]
  · have missing := mt (settled_iff ..).mpr ok
    cases o <;> by_cases no : d.operative=.no <;> simp [Reading,ok,missing,no]



structure Report where
  balance : Balance
  right : Result
  cause : Cession.Basis
  original : Bundle
  decision : Decision

def Report.forSurety (a : Report) : Bond × Bundle := (a.right.successor,a.original)

def Report.forCreditor (a : Report) : Option (Bond × Bundle) :=
  if a.right.held=0 then none else
    some ({a.original.term.debt with units:=a.right.held},a.original)

def run (t : Tariff) (h : Wire) (xs : Earlier) (d : File) : Option Report := do
  let (w,z) ← principal h xs
  if admissible t h xs d w z then
    some ⟨w,z,(entry (book h w).payment).cause,d.old,
      assess t d (responsibility d.incident h.cut) h.debt.due z.successor.units⟩
  else none

def Allowed (t : Tariff) (h : Wire) (xs : Earlier) (d : File) (a : Report) : Prop :=
  Payment h xs a.balance a.right ∧ Linked t h xs d a.balance a.right ∧
  a.cause=.expense (.surety h.debt.principal h.cover.guaranty.surety)
    (book h a.balance).payment.paid ∧
  a.original=d.old ∧
  Reading d (responsibility d.incident h.cut) h.debt.due (credited h)
    a.right.held a.decision

theorem assessed {t h xs d w z} (p : Payment h xs w z) (l : Linked t h xs d w z) (o) :
    assess t d (responsibility d.incident h.cut) h.debt.due z.successor.units=o ↔
    Reading d (responsibility d.incident h.cut) h.debt.due (credited h) z.held o := by
  obtain ⟨_,e,_,_,sum,prev,_⟩ := p.amounts
  rw [←e]
  exact assess_iff l.1.2.1 (by omega) sum _ _

theorem run_iff (t h xs d a) : run t h xs d=some a ↔ Allowed t h xs d a := by
  constructor
  · intro ok
    obtain ⟨⟨w,z⟩,u,k⟩ := Option.bind_eq_some.mp ok
    have p := (principal_iff ..).mp u
    dsimp only at k
    split at k
    · next q =>
      cases k
      have l := (admissible_iff ..).mp q
      exact ⟨p,l,rfl,rfl,(assessed p l _).mp rfl⟩
    · contradiction
  · cases a with
    | mk w z cause original decision =>
      dsimp only [Allowed]
      rintro ⟨p,l,c,b,r⟩
      have e := (assessed p l _).mpr r
      subst cause original
      simp [run,(principal_iff ..).mpr p,(admissible_iff ..).mpr l,e]
      rfl

theorem exists_iff (t h xs d) :
    (∃ a, run t h xs d=some a) ↔ ∃ w z, Payment h xs w z ∧ Linked t h xs d w z := by
  constructor
  · rintro ⟨a,k⟩
    obtain ⟨p,l,_⟩ := (run_iff ..).mp k
    exact ⟨_,_,p,l⟩
  · rintro ⟨w,z,p,l⟩
    exact ⟨⟨w,z,(entry (book h w).payment).cause,d.old,
      assess t d (responsibility d.incident h.cut) h.debt.due z.successor.units⟩,
      (run_iff ..).mpr ⟨p,l,rfl,rfl,(assessed p l _).mp rfl⟩⟩



theorem transfer_iff (t h xs d o) :
    (∃ a, run t h xs d=some a ∧ a.decision=o) ↔
    Facts h xs ∧ Linked t h xs d (settlement h) (content h) ∧
    Reading d (responsibility d.incident h.cut) h.debt.due (credited h)
      (h.debt.due-credited h) o := by
  constructor
  · rintro ⟨a,k,rfl⟩
    obtain ⟨p,l,_,_,r⟩ := (run_iff ..).mp k
    obtain ⟨f,e,u⟩ := (payment_iff ..).mp p
    rw [e,u] at l
    rw [u] at r
    exact ⟨f,l,r⟩
  · rintro ⟨f,l,r⟩
    have p := (payment_iff h xs (settlement h) (content h)).mpr ⟨f,rfl,rfl⟩
    let a : Report := ⟨settlement h,content h,(entry (book h (settlement h)).payment).cause,
      d.old,o⟩
    exact ⟨a,(run_iff ..).mpr ⟨p,l,rfl,rfl,r⟩,rfl⟩

theorem unique {t h xs d a b} (p : Allowed t h xs d a) (q : Allowed t h xs d b) : a=b :=
  Option.some.inj (((run_iff ..).mpr p).symm.trans ((run_iff ..).mpr q))

theorem unchanged {t h xs d a} (k : run t h xs d=some a) :
    a.forSurety=({h.debt.principal with creditor:=h.cover.guaranty.surety,units:=credited h},d.old) ∧
    (a.forCreditor=none ↔ credited h=h.debt.due) ∧
    (credited h<h.debt.due →
      a.forCreditor=some ({h.debt.principal with units:=h.debt.due-credited h},d.old)) ∧
    a.right.terms=h.terms ∧ a.right.date=h.receipt.time := by
  obtain ⟨p,l,_,e,_⟩ := (run_iff ..).mp k
  obtain ⟨i,u,v,_⟩ := p.identity
  obtain ⟨_,size,_,_,sum,_,full⟩ := p.amounts
  refine ⟨by rw [Report.forSurety,i,e],?_,?_,u,v⟩
  · simp [Report.forCreditor,full]
  · intro small
    have pos : a.right.held≠0 := by omega
    have rem : a.right.held=h.debt.due-credited h := by omega
    rw [Report.forCreditor,if_neg pos,e,l.1.1.1,rem]

theorem objections {t h xs d a} (k : run t h xs d=some a)
    {p} (mem : p ∈ d.old.pleas) (v b r) :
    let c := book h a.balance
    p ∈ a.forSurety.2.pleas ∧
    (∀ debt bundle, a.forCreditor=some (debt,bundle) → p ∈ bundle.pleas) ∧
    Alert.oppose v b r (quiet h d.toDossier) p.defect c.payment c.claim c.paid c.reading c.clauses
      a.right.successor h.cut=some false := by
  obtain ⟨pay,l,_,e,_⟩ := (run_iff ..).mp k
  have m : p ∈ a.original.pleas := e.symm ▸ mem
  refine ⟨m,?_,(l.1.oppose pay mem v b r).2⟩
  intro debt bundle k
  unfold Report.forCreditor at k
  split at k
  · contradiction
  · cases k; exact m


theorem shares_iff {t h xs d a} (k : run t h xs d=some a) (s : Allocation) :
    a.decision=.shares s ↔
    Settled d (responsibility d.incident h.cut) ∧ d.old.term.division=.proportional ∧
    s.total=pool t d (responsibility d.incident h.cut) h.debt.due ∧
    Portions h.debt.due (credited h) a.right.held s := by
  obtain ⟨p,l,_,_,_⟩ := (run_iff ..).mp k
  have prev := p.amounts.2.2.2.2.2.1
  have le : h.debt.due≤h.debt.principal.units := by omega
  constructor
  · intro e
    have r := ((run_iff ..).mp k).2.2.2.2
    rw [e,Reading] at r
    exact ⟨r.1,r.2.1,((pool_iff l.1.2.1 le ..).mpr r.2.2.1).symm,r.2.2.2⟩
  · rintro ⟨u,div,g,j⟩
    have alt : Allowed t h xs d {a with decision:=.shares s} := by
      obtain ⟨_,_,c,o,_⟩ := (run_iff ..).mp k
      exact ⟨p,l,c,o,u,div,(pool_iff l.1.2.1 le ..).mp g.symm,j⟩
    exact congrArg Report.decision (unique ((run_iff ..).mp k) alt)

theorem singleLimit {t h xs d a s} (k : run t h xs d=some a) (e : a.decision=.shares s) :
    0<s.denominator ∧ s.denominator=h.debt.due ∧
    s.surety=a.right.successor.units*s.total ∧ s.creditor=a.right.held*s.total ∧
    s.total≤t h.debt.due ∧ s.total≤d.old.term.cap ∧
    s.surety+s.creditor=s.denominator*s.total ∧
    s.surety+s.creditor≤s.denominator*d.old.term.cap := by
  obtain ⟨_,_,g,den,sp,ck⟩ := (shares_iff k s).mp e
  obtain ⟨pos,sz,_,_,sum,_⟩ := ((run_iff ..).mp k).1.amounts
  rw [←sz] at sp
  have lim : s.total≤t h.debt.due ∧ s.total≤d.old.term.cap := by
    rw [g,pool]
    split <;> omega
  have both : s.surety+s.creditor=s.denominator*s.total := by
    rw [sp,ck,←Nat.add_mul,Nat.add_comm,sum,den]
  exact ⟨by omega,den,sp,ck,lim.1,lim.2,both,
    both ▸ Nat.mul_le_mul_left _ lim.2⟩

theorem successfulPlea {t h xs d a s} (k : run t h xs d=some a)
    (e : a.decision=.shares s) {p : Plea} (m : p ∈ d.old.pleas) (yes : p.merits=.yes) :
    s.total=0 ∧ s.surety=0 ∧ s.creditor=0 := by
  obtain ⟨_,_,g,_,sp,ck⟩ := (shares_iff k s).mp e
  have no : ¬ chargeable d (responsibility d.incident h.cut)=true := by
    intro u
    have v := ((chargeable_iff ..).mp u).2 p m
    rw [yes] at v
    contradiction
  rw [pool,if_neg no] at g
  simp [g,sp,ck]

theorem suspend {t h xs d a} (k : run t h xs d=some a) :
    (a.decision=.indivisible ↔
      Settled d (responsibility d.incident h.cut) ∧ d.old.term.division=.indivisible) ∧
    (a.decision=.disputed ↔ d.operative≠.no ∧ ¬ Settled d (responsibility d.incident h.cut)) := by
  have both (o) : a.decision=o ↔ Reading d (responsibility d.incident h.cut)
      h.debt.due (credited h) a.right.held o := by
    obtain ⟨p,l,c,b,r⟩ := (run_iff ..).mp k
    exact ⟨fun e => e ▸ r,fun u => congrArg Report.decision
      (unique ((run_iff ..).mp k)
        (show Allowed t h xs d {a with decision:=o} from ⟨p,l,c,b,u⟩))⟩
  exact ⟨both .indivisible,both .disputed⟩



theorem stages_iff (t h xs d a) : run t h xs d=some a ↔
    carry t h xs d.toDossier=some ⟨a.balance,a.right,a.cause,a.original,d.operative⟩ ∧
    d.incident.breach.debt=h.debt.principal ∧ d.incident.breach.kind=.missing ∧
    a.right.terms.due.earlier d.incident.breach.event=true ∧
    a.right.date.earlier d.incident.breach.event=true ∧
    d.incident.breach.event.through h.cut=true ∧
    Reading d (responsibility d.incident h.cut) h.debt.due (credited h) a.right.held a.decision := by
  cases a with
  | mk w z cause b o =>
    simp only [run_iff,Allowed,payment_iff,Linked,carry_iff]
    constructor
    · rintro ⟨⟨f,rfl,rfl⟩,⟨s,m,i,u,v,k⟩,c,e,j⟩
      exact ⟨⟨f,s,rfl,rfl,c,e,True.intro⟩,m,i,u,v,k,j⟩
    · rintro ⟨⟨f,s,rfl,rfl,c,e,_⟩,m,i,u,v,k,j⟩
      exact ⟨⟨f,rfl,rfl⟩,⟨s,m,i,u,v,k⟩,c,e,j⟩



theorem sameTable {t h xs d a} (k : run t h xs d=some a) (u : Tariff) :
    run u h xs d=some a ↔ verify u h.debt.principal.units d.old.term.rows=true := by
  rw [run_iff,verify_iff]
  constructor
  · intro p; exact p.2.1.1.2.1
  · intro g
    obtain ⟨p,⟨⟨m,_,s⟩,i⟩,r⟩ := (run_iff ..).mp k
    exact ⟨p,⟨⟨m,g,s⟩,i⟩,r⟩

theorem positive_iff {t h xs d a} (k : run t h xs d=some a) :
    (∃ s, a.decision=.shares s ∧ 0<s.surety ∧ 0<s.creditor) ↔
    credited h<h.debt.due ∧ d.operative=.yes ∧ d.old.term.division=.proportional ∧
    Chargeable d (responsibility d.incident h.cut) ∧
    0<t h.debt.due ∧ 0<d.old.term.cap := by
  obtain ⟨pos,eq,_,_,sum,_⟩ := ((run_iff ..).mp k).1.amounts
  constructor
  · rintro ⟨s,ds,_,ck⟩
    obtain ⟨ready,div,price,_,_,old⟩ := (shares_iff k s).mp ds
    have heldPos : 0<a.right.held := by
      apply Nat.pos_of_ne_zero
      intro zero
      simp [old,zero] at ck
    have paid : 0<s.total := by
      apply Nat.pos_of_ne_zero
      intro zero
      simp [old,zero] at ck
    rw [price,pool] at paid
    split at paid
    · next g => exact ⟨by omega,ready.1,div,(chargeable_iff ..).mp g,Nat.lt_min.mp paid⟩
    · omega
  · rintro ⟨part,yes,div,ch,f,c⟩
    let b := min (t h.debt.due) d.old.term.cap
    have nz : 0<b := Nat.lt_min.mpr ⟨f,c⟩
    have ready : Settled d (responsibility d.incident h.cut) :=
      ⟨yes,by rw [div]; decide,Or.inl ch.1,fun p m => Or.inr (ch.2 p m)⟩
    refine ⟨⟨b,h.debt.due,credited h*b,a.right.held*b⟩,(shares_iff k _).mpr
      ⟨ready,div,?_,rfl,rfl,rfl⟩,Nat.mul_pos (by omega) nz,Nat.mul_pos (by omega) nz⟩
    rw [pool,if_pos ((chargeable_iff ..).mpr ch)]

end Dogma.Personal.Transfer.AccessoryTariff
