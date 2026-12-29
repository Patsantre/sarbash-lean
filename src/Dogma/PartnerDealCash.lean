import Dogma.PartnerDeal



set_option autoImplicit false
namespace Dogma.PartnerDeal
open Secondary Secondary.Means.Instant Secondary.Means.Instant.Presentation.Members
open Offset.Register.Audit

structure Sources where
  bank : Bank
  other : Option Catalog.Name



def candidate (b : Book) (x : Case) (t : Moment) (a : Title) :=
  Catalog.id a.b != Catalog.id x.a.b && datedClaim a &&
    (rows b a t).all (checked b a t)
where
  datedClaim (z : Title) := match z.claim.term with
    | .on u => z.birth.through u
    | _ => true



def complete (b : Book) (x : Case) (t : Moment) (s : Sources) :=
  b.debts.all fun a =>
    !(a.birth.through t && Offset.reciprocal x.a.b a.b &&
      Offset.sameKind x.a.claim a.claim && a.right != .no) ||
    s.other == some (Catalog.id a.b)

def Complete (b : Book) (x : Case) (t : Moment) (s : Sources) :=
  ∀ a ∈ b.debts, a.birth.through t=true → x.a.b.debtor=a.b.creditor →
    x.a.b.creditor=a.b.debtor → Offset.sameKind x.a.claim a.claim=true →
    a.right≠.no → s.other=some (Catalog.id a.b)

theorem included (b x t s) : complete b x t s=true ↔ Complete b x t s := by
  rw [complete,List.all_eq_true]
  apply forall_congr'; intro a
  apply forall_congr'; intro _
  have p (c d : Bool) : (!c || d)=true ↔ (c=true → d=true) := by
    cases c <;> cases d <;> decide
  rw [p]
  simp [Offset.reciprocal,and_imp]

def locate (b : Book) (x : Case) (t : Moment) (s : Sources) : Option (Option Title) :=
  if (currentBank s.bank t && correct x.a.b s.bank) && complete b x t s then
    match s.other with
    | none => some none
    | some i => (unique (titles b i)).bind fun a =>
      if candidate b x t a then some (some a) else none
  else none

def Resources (b : Book) (x : Case) (t : Moment) (s : Sources) (y : Option Title) :=
  DueFrom x.a.b s.bank t ∧ Complete b x t s ∧
    ((s.other=none ∧ y=none) ∨
     ∃ i a, s.other=some i ∧ titles b i=[a] ∧ y=some a ∧
       Catalog.id a.b ≠ Catalog.id x.a.b ∧
       (∀ u, a.claim.term=.on u → a.birth.through u=true) ∧
       ∀ e ∈ rows b a t, Posted b a t e)

theorem located (b x t s y) : locate b x t s=some y ↔ Resources b x t s y := by
  have dated (a : Title) : candidate.datedClaim a=true ↔
      ∀ u, a.claim.term=.on u → a.birth.through u=true := by
    cases h : a.claim.term <;> simp [candidate.datedClaim,h]
  have cand (a : Title) :
      (if candidate b x t a then some (some a) else none)=some y ↔
      y=some a ∧ candidate b x t a=true := by
    cases candidate b x t a <;> simp [eq_comm]
  cases h : s.other <;> cases k : currentBank s.bank t && correct x.a.b s.bank <;>
    cases z : complete b x t s <;>
    simp [Resources,locate,←bank_iff,←included,h,k,z,Option.bind_eq_some,one,cand,eq_comm (a:=none)]
  simp [candidate,dated,List.all_eq_true,posting,and_assoc]



def probe (x : Case) (y : Title) (t : Moment) : Offset.Pair :=
  {active:=Catalog.encode x.a.claim, passive:=Catalog.encode y.claim,
   notice:=⟨0,y.b.deal,t,⟨x.a.b.creditor,y.b.creditor,
     Catalog.serial x.a.b,Catalog.serial y.b,1,none⟩⟩}

def canNet (law : Offset.Reading) (x : Case) (a : Title) (t : Moment) :=
  a.birth.through t &&
    Means.could {x.g.link with debt:=Catalog.bond x.a.b} law (probe x a t) t

theorem netting (law x a t) : canNet law x a t=true ↔
    a.birth.through t=true ∧ Catalog.id a.b ≠ Catalog.id x.a.b ∧
    x.a.b.conduct=.doAct ∧ a.b.conduct=.doAct ∧
    x.a.b.debtor=a.b.creditor ∧ x.a.b.creditor=a.b.debtor ∧
    Offset.sameKind x.a.claim a.claim=true ∧ Offset.Clear law (probe x a t) t := by
  have diff : Catalog.serial a.b≠Catalog.serial x.a.b ↔
      Catalog.id a.b≠Catalog.id x.a.b := not_congr (Catalog.distinct (Catalog.id a.b) (Catalog.id x.a.b))
  simp only [canNet,Bool.and_eq_true,Means.could_iff,Means.SetOff]
  change _ ∧ Catalog.bond x.a.b=Catalog.bond x.a.b ∧ Catalog.serial a.b≠Catalog.serial x.a.b ∧
    x.a.b.conduct=.doAct ∧ a.b.conduct=.doAct ∧ x.a.b.debtor=a.b.creditor ∧
    x.a.b.creditor=a.b.debtor ∧ x.a.claim.b.object=a.claim.b.object ∧
    ((∃ c,x.a.claim.b.object=.money c) ∨
      (∃ g,x.a.claim.b.object=.thing g) ∧ x.a.claim.fungible=true ∧ a.claim.fungible=true) ∧
    Offset.Clear law (probe x a t) t ↔ _
  simp only [diff,Offset.kind_iff,true_and,eq_self_iff_true,and_assoc]

structure Policy where
  offset : Offset.Reading := {}
  treatment : Means.Reading := .uncovered

def otherRight (y : Option Title) := (y.map Title.right).getD Evidence.no
def choices (s : Sources) (y : Option Title) :=
  (otherRight y).options.bind fun owes => s.bank.order.permit.options.map (Prod.mk owes)

def Consistent (s : Sources) (y : Option Title) (c : Bool × Bool) :=
  (otherRight y).allows c.1=true ∧ s.bank.order.permit.allows c.2=true

theorem chosen (s y c) : c ∈ choices s y ↔ Consistent s y c := by
  cases c
  simp [choices,Consistent,Joint.collect,List.mem_map,Evidence.option_iff]

def offset (p : Policy) (b : Book) (d : Writ) (x : Case) (y : Option Title) (owns : Bool) :=
  match y with
  | none => 0
  | some a => if owns && canNet p.offset x a d.time then
      min (account b x.a d.time).openAmount (account b a d.time).openAmount
    else 0

def bankAmount (b : Book) (d : Writ) (x : Case) (s : Sources) (permitted : Bool) :=
  debit x.a.b s.bank d.time true permitted (account b x.a d.time).openAmount



def own (b : Book) (d : Writ) (x : Case) :=
  Receipts.total ((rows b x.a d.time).filter fun e => e.what.giver == d.what.body.against)

def limit (b : Book) (d : Writ) (x : Case) := x.g.link.bound - own b d x
def later (b : Book) (d : Writ) (x : Case) :=
  opening b x d - (account b x.a d.time).openAmount

theorem partition (b d x) :
    later b d x + (account b x.a d.time).openAmount=opening b x d ∧
    later b d x = min (opening b x d) (Receipts.total
      ((rows b x.a d.time).filter fun e => !(e.time.earlier x.h.request.time))) := by
  have f (es : List Capital.Entry) :
      Receipts.total (es.filter fun e => e.time.earlier x.h.request.time) +
      Receipts.total (es.filter fun e => !(e.time.earlier x.h.request.time)) =
      Receipts.total es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases k : e.time.earlier x.h.request.time <;>
        simp [List.filter_cons,k,Receipts.total] <;> omega
  have h := f (rows b x.a d.time)
  simp only [later,opening,account,settle,paid]
  omega

def range (p : Policy) (b : Book) (d : Writ) (x : Case) (s : Sources)
    (y : Option Title) (c : Bool × Bool) :=
  amounts p.treatment (opening b x d) (window x d) (later b d x)
    (offset p b d x y c.1) (bankAmount b d x s c.2) (limit b d x)

def answer (p : Policy) (b : Book) (d : Writ) (x : Case) (s : Sources) (y : Option Title) :=
  Evidence.conclude ((choices s y).bind fun c => ends (range p b d x s y c))
    (answerAt d.what.body.quantity)



def Reading (p : Policy) (b : Book) (d : Writ) (x : Case) (s : Sources)
    (y : Option Title) (q : Bool) :=
  ∃ c, Consistent s y c ∧ ∃ n k,
    Means.Course (opening b x d) (window x d) (later b d x) 0 n n ∧
    let m : Means.Means := ⟨offset p b d x y c.1,bankAmount b d x s c.2,k⟩
    Means.admissible m=true ∧
    decide (d.what.body.quantity ≤
      min (limit b d x) (Means.access p.treatment n (Means.union m)))=q

theorem outcomes (p b d x s y q) (ok : Bound b d x) :
    (answer p b d x s y).allows q=true ↔ Reading p b d x s y q := by
  have h := (sizes ok).2
  have a := Nat.le_trans h.1 h.2
  have k := (partition b d x).1
  have u : later b d x ≤ opening b x d := by omega
  rw [answer,Evidence.conclude_iff]
  constructor
  · rintro ⟨z,m,v⟩
    obtain ⟨c,g,j⟩ := Joint.collect.mp m
    obtain ⟨r,l,t⟩ := (ends_iff _ _ _).mp ⟨z,j,v⟩
    obtain ⟨n,i,w,f,rfl⟩ := (amounts_iff _ _ _ _ _ _ _ _ a u).mp l
    exact ⟨c,(chosen ..).mp g,n,i,w,f,t⟩
  · rintro ⟨c,g,n,i,w,f,t⟩
    obtain ⟨z,m,v⟩ := (ends_iff (range p b d x s y c) _ _).mpr
      ⟨_,(amounts_iff _ _ _ _ _ _ _ _ a u).mpr ⟨n,i,w,f,rfl⟩,t⟩
    exact ⟨z,Joint.collect.mpr ⟨c,(chosen ..).mpr g,m⟩,v⟩



theorem live (p b d x s y) (ok : Bound b d x) :
    (∃ q, (answer p b d x s y).allows q=true) ↔ ∃ c, Consistent s y c := by
  simp only [outcomes p b d x s y _ ok]
  constructor
  · rintro ⟨_,c,h,_⟩
    exact ⟨c,h⟩
  · rintro ⟨c,h⟩
    have j := (sizes ok).2
    have m := (partition b d x).1
    have f := (Means.live (opening b x d) (window x d) (later b d x) 0
      (Nat.le_trans j.1 j.2) (by omega)).1
    rw [Nat.sub_zero] at f
    refine ⟨_,c,h,_,0,f,?_,rfl⟩
    simp [Means.admissible]

structure Report where
  money : Dogma.Account
  ruling : Evidence
  deriving Repr, DecidableEq

def cash (p : Policy) (b : Book) (d : Presentation.Demand) (s : Sources) :
    Option Report := do
  let w := fromCash d
  let x ← select b w
  let y ← locate b x d.time s
  some ⟨account b x.a d.time,answer p b w x s y⟩

def Ready (b : Book) (d : Presentation.Demand) (s : Sources) (x : Case) (y : Option Title) :=
  Bound b (fromCash d) x ∧ Resources b x d.time s y

theorem determined {e f : Evidence} (h : ∀ q, e.allows q=true ↔ f.allows q=true) : e=f := by
  have a := h true
  have b := h false
  clear h
  cases e <;> cases f <;> simp [Evidence.allows] at a b ⊢

theorem cash_iff (p b d s r) : cash p b d s=some r ↔
    ∃ x y, Ready b d s x y ∧ Balances x.a.b.units (paid b x.a d.time) r.money ∧
      ∀ q, r.ruling.allows q=true ↔ Reading p b (fromCash d) x s y q := by
  simp only [cash,bind,Option.bind_eq_some,selected,located,Option.some.injEq]
  constructor
  · rintro ⟨x,h,y,j,rfl⟩
    exact ⟨x,y,⟨h,j⟩,(balance ..).2.2,fun q => outcomes _ _ _ _ _ _ q h⟩
  rintro ⟨x,y,⟨h,j⟩,u,k⟩
  have e := determined (fun q => (outcomes p b (fromCash d) x s y q h).trans (k q).symm)
  refine ⟨x,h,y,j,?_⟩
  have g : account b x.a d.time=r.money := (settle_iff ..).mpr u
  rw [g,e]

theorem given {b d s x y} (p : Policy) (ok : Ready b d s x y) :
    cash p b d s=some ⟨account b x.a d.time,answer p b (fromCash d) x s y⟩ :=
  (cash_iff ..).mpr ⟨x,y,ok,(balance ..).2.2,fun q => outcomes _ _ _ _ _ _ q ok.1⟩

theorem bounds {p b d x s y} (h : Bound b d x) (r : Reading p b d x s y true) :
    d.what.body.quantity + paid b x.a d.time ≤ x.a.b.units ∧
    d.what.body.quantity + own b d x ≤ x.g.link.bound ∧
    d.what.body.quantity ≤ x.h.request.what.amount ∧ Trigger x d d.what.body.quantity := by
  obtain ⟨c,_,n,k,f,_,q⟩ := r
  have l := Means.same _ _ _ _ _ _ f
  have pos := (sizes h).1
  rw [decide_eq_true_eq,Nat.le_min] at q
  have le : d.what.body.quantity ≤ n := ((Means.size _ _ _ _ pos).mp q.2).1
  have count := (partition b d x).1
  have left : d.what.body.quantity ≤ (account b x.a d.time).openAmount := by omega
  change d.what.body.quantity ≤ x.a.b.units-paid b x.a d.time at left
  unfold limit at q
  exact ⟨by omega,by omega,(sequence h).mp (by omega)⟩

theorem permission {p b d s r} (h : cash p b d s=some r)
    (yes : r.ruling.allows true=true) :
    ∃ x y, Ready b d s x y ∧ d.what.amount ≤ r.money.openAmount ∧
      d.what.amount + paid b x.a d.time ≤ x.a.b.units ∧
      d.what.amount + own b (fromCash d) x ≤ x.g.link.bound ∧
      d.what.amount ≤ x.h.request.what.amount ∧ Trigger x (fromCash d) d.what.amount := by
  obtain ⟨x,y,j,u,k⟩ := (cash_iff ..).mp h
  have a := bounds j.1 ((k true).mp yes)
  refine ⟨x,y,j,?_,a⟩
  have am : d.what.amount + paid b x.a d.time ≤ x.a.b.units := a.1
  rw [←(settle_iff ..).mpr u]
  simp only [settle]
  omega

theorem exhausted {p b d s x y r} (ok : Ready b d s x y)
    (h : cash p b d s=some r) (z : x.a.b.units ≤ paid b x.a d.time) :
    r.money.openAmount=0 ∧ r.money.extra=paid b x.a d.time-x.a.b.units ∧
    r.ruling.allows true=false := by
  obtain rfl := Option.some.inj (h.symm.trans (given p ok))
  refine ⟨Nat.sub_eq_zero_of_le z,rfl,?_⟩
  apply Bool.eq_false_iff.mpr
  intro yes
  have v := (bounds ok.1 ((outcomes p b (fromCash d) x s y true ok.1).mp yes)).1
  have w : d.what.amount + paid b x.a d.time ≤ x.a.b.units := v
  have pos : 0 < d.what.amount := (sizes ok.1).1
  omega



theorem noMeans {b d x s} (p : Policy) (ok : Bound b d x)
    (all : window x d=opening b x d) (empty : s.bank.funds.amount=0)
    (permit : s.bank.order.permit≠.conflict) (q : Bool) :
    Reading p b d x s none q ↔
      decide (d.what.body.quantity + paid b x.a d.time ≤ x.a.b.units ∧
        d.what.body.quantity + own b d x ≤ x.g.link.bound)=q := by
  have pos := (sizes ok).1
  have part := (partition b d x).1
  have bank (f : Bool) : bankAmount b d x s f=0 := by
    unfold bankAmount debit
    split <;> simp [empty]
  have calculation (k : Nat) :
      decide (d.what.body.quantity ≤ min (limit b d x)
        (Means.access p.treatment (account b x.a d.time).openAmount
          (Means.union ⟨0,0,k⟩))) =
      decide (d.what.body.quantity + paid b x.a d.time ≤ x.a.b.units ∧
        d.what.body.quantity + own b d x ≤ x.g.link.bound) := by
    have z : Means.union ⟨0,0,k⟩=0 := by simp [Means.union]
    rw [z,(Means.endpoints p.treatment (account b x.a d.time).openAmount 0).1,Bool.eq_iff_iff]
    simp only [decide_eq_true_eq,limit,account,settle]
    omega
  constructor
  · rintro ⟨c,_,n,k,h,_,v⟩
    have eq : n=(account b x.a d.time).openAmount := by
      have f := Means.same _ _ _ _ _ _ h
      omega
    rw [eq,bank] at v
    exact (calculation k).symm.trans v
  · intro a
    have possible : ∃ f, s.bank.order.permit.allows f=true := by
      cases e : s.bank.order.permit with
      | yes => exact ⟨true,rfl⟩
      | no | unknown => exact ⟨false,rfl⟩
      | conflict => exact (permit e).elim
    obtain ⟨f,m⟩ := possible
    refine ⟨(false,f),⟨rfl,m⟩,(account b x.a d.time).openAmount,0,?_,?_,?_⟩
    · rw [←Means.path_iff]
      simp only [Means.path,decide_eq_true_eq]
      omega
    · rw [bank]; rfl
    · rw [bank]
      exact (calculation 0).trans a

theorem exactCash {b d s x} (p : Policy) (ok : Ready b d s x none)
    (all : window x (fromCash d)=opening b x (fromCash d))
    (empty : s.bank.funds.amount=0) (permit : s.bank.order.permit≠.conflict) :
    cash p b d s=some ⟨account b x.a d.time,.yes⟩ ↔
      d.what.amount + paid b x.a d.time ≤ x.a.b.units ∧
      d.what.amount + own b (fromCash d) x ≤ x.g.link.bound := by
  rw [given p ok,Option.some.injEq,Report.mk.injEq,eq_self_iff_true,true_and]
  have e (q) := (outcomes p b (fromCash d) x s none q ok.1).trans
    (noMeans p ok.1 all empty permit q)
  constructor
  · intro h
    exact of_decide_eq_true ((e true).mp (by rw [h]; rfl))
  · intro a
    apply determined
    intro q
    rw [e q]
    cases q <;> simp [fromCash,Evidence.allows] at a ⊢ <;> simp_all [fromCash]



theorem failedDebit {b d s x i} (p : Policy) (ok : Ready b d s x none)
    (all : window x (fromCash d)=opening b x (fromCash d))
    (attempt : emptyAttempt x.a.b s.bank d.time (account b x.a d.time).openAmount i=true) :
    i.transferred=0 ∧ i.deal=d.deal ∧ i.debt=d.what.debt ∧ i.time=d.time ∧
    (cash p b d s=some ⟨account b x.a d.time,.yes⟩ ↔
      d.what.amount + paid b x.a d.time ≤ x.a.b.units ∧
      d.what.amount + own b (fromCash d) x ≤ x.g.link.bound) := by
  obtain ⟨_,perm,_,de,_,_,k,_,t,_,_,_,z,f⟩ := (empty_iff ..).mp attempt
  have m := identity ok.1
  exact ⟨z,de.trans m.2.1,k.trans m.2.2.1,t,exactCash p ok all f (by rw [perm];decide)⟩

end Dogma.PartnerDeal
