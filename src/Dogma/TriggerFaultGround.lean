import Dogma.TriggerFaultCure




set_option autoImplicit false

namespace Dogma.Guarantee.Call.Trigger.Fault

inductive Clause where
  | delay (phase : Phase)
  | defectByDue
  | defectByCall
  | uncured
  | risk (key : Key)
  deriving DecidableEq, Repr


structure Cover where
  instrument : Key
  code : Key
  alternatives : List Clause

def cause : Clause → Cause
  | .delay _ => .defaulted
  | .defectByDue | .defectByCall | .uncured => .defective
  | .risk k => .another k


def ordinary (r : Clause) : Bool :=
  match cause r with
  | .defaulted | .defective => true
  | .another _ => false

theorem ordinary_iff (r) : ordinary r = true ↔
    cause r = .defaulted ∨ cause r = .defective := by
  cases r <;> simp [ordinary,cause]

def fact (g : Undertaking) (h : History) (t : Moment) : Clause → Evidence
  | .delay p => delay h t p
  | .defectByDue => if h.c.due.through t then quality h h.c.due else .unknown
  | .defectByCall => quality h t
  | .uncured => state h t .outstanding
  | .risk k => harm g h.c t h.other k

def Loss (g : Undertaking) (h : History) (t : Moment) (k : Key) :=
  h.other.contract = h.c.debt.deal ∧ h.other.person = g.parties.named ∧
  h.other.key = k ∧ h.other.date.through t = true ∧
  h.other.actual < h.other.without ∧ h.other.caused = .yes

def Happened (g : Undertaking) (h : History) (t : Moment) : Clause → Prop
  | .delay p => Late h t p
  | .defectByDue => h.c.due.through t = true ∧ Defective h h.c.due
  | .defectByCall => Defective h t
  | .uncured => Outstanding h t
  | .risk k => Loss g h t k

theorem fact_iff (g h t r) : fact g h t r = .yes ↔ Happened g h t r := by
  cases r with
  | delay p => exact delay_iff ..
  | defectByDue => cases e : h.c.due.through t <;> simp [fact,Happened,e,quality_iff]
  | defectByCall => exact quality_iff ..
  | uncured => exact outstanding_iff ..
  | risk _ => exact adverse ..

def grounds (g : Undertaking) (p : Cover) (h : History) (t : Moment) :=
  if scope g h.c && p.instrument == g.id && p.code == g.trigger
  then p.alternatives.filter fun r => fact g h t r == Evidence.yes
  else []

def Ground (g : Undertaking) (p : Cover) (h : History) (t : Moment) (r : Clause) :=
  issue .applicant g h.c.debt h.c.request = true ∧
  h.c.debt.conduct = .doAct ∧ 0 < h.c.debt.units ∧
  p.instrument = g.id ∧ p.code = g.trigger ∧ r ∈ p.alternatives ∧ Happened g h t r

theorem grounds_iff (g p h t r) : r ∈ grounds g p h t ↔ Ground g p h t r := by
  unfold grounds
  split
  · next v =>
    simp [scope,and_assoc] at v
    obtain ⟨i,m,n,a,b⟩ := v
    simp [Ground,List.mem_filter,i,m,n,a,b,fact_iff]
  · next v =>
    simp [scope,and_assoc] at v
    simp [Ground]
    exact fun i m n a b => False.elim (v i m n a b)

theorem other_iff (g p h t k) : Clause.risk k ∈ grounds g p h t ↔
    p.instrument = g.id ∧ Clause.risk k ∈ p.alternatives ∧
    occurs g h.c t h.other p.code (.another k) = some .yes := by
  rw [grounds_iff]
  have z : occurs g h.c t h.other p.code (.another k) = some .yes ↔
      (scope g h.c = true ∧ g.trigger = p.code) ∧ Loss g h t k := by
    have loss : Loss g h t k ↔ harm g h.c t h.other k = .yes := (adverse ..).symm
    rw [loss]
    simp only [occurs,Bool.and_eq_true,beq_iff_eq]
    split <;> simp_all
  rw [z]
  simp only [Ground,Happened,scope,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d,e,f,j⟩
    exact ⟨d,f,⟨⟨⟨a,b⟩,c⟩,e.symm⟩,j⟩
  · rintro ⟨d,f,⟨⟨⟨a,b⟩,c⟩,e⟩,j⟩
    exact ⟨a,b,c,d,e.symm,f,j⟩

theorem classified (g p h t r) (m : r ∈ grounds g p h t) :
    (ordinary r = true ∧
      (Late h t .deadline ∨ Defective h h.c.due ∨ Defective h t)) ∨
    (∃ k, r = .risk k ∧ Loss g h t k) := by
  obtain ⟨_,_,_,_,_,_,z⟩ := (grounds_iff ..).mp m
  cases r with
  | delay phase =>
    left
    refine ⟨rfl,Or.inl ?_⟩
    cases phase with
    | deadline => exact z
    | current => exact (delay_iff ..).mp (current_implies_late ((delay_iff ..).mpr z))
  | defectByDue => exact .inl ⟨rfl,.inr (.inl z.2)⟩
  | defectByCall => exact .inl ⟨rfl,.inr (.inr z)⟩
  | uncured => exact .inl ⟨rfl,.inr (.inr z.1)⟩
  | risk k => exact .inr ⟨k,rfl,z⟩



def sent (x : Review.Inquiry) (f : Request) :=
  f.main.guarantee == x.base.id && f.main.fromParty == x.base.parties.named &&
  f.main.toParty == x.base.parties.guarantor &&
  (Review.point f.main.sent).through (Review.point x.filed)

def Sent (x : Review.Inquiry) (f : Request) :=
  f.main.guarantee = x.base.id ∧ f.main.fromParty = x.base.parties.named ∧
  f.main.toParty = x.base.parties.guarantor ∧
  (Review.point f.main.sent).through (Review.point x.filed) = true

theorem sent_iff (x f) : sent x f = true ↔ Sent x f := by
  simp [sent,Sent,and_assoc]

def demand (f : Request) : Guarantee.Demand :=
  ⟨f.main.guarantee,f.main.fromParty,f.main.toParty,f.subject,f.ground,f.requested⟩

def directed (x : Review.Inquiry) (f : Request) :=
  x.linked == x.base.secured && called x.base (demand f)

theorem directed_iff (x f) : directed x f = true ↔
    x.linked = x.base.secured ∧ f.main.guarantee = x.base.id ∧
    f.main.fromParty = x.base.parties.named ∧ f.main.toParty = x.base.parties.guarantor ∧
    f.subject = x.base.object ∧ f.ground = x.base.trigger ∧ 0 < f.requested := by
  simp [directed,called_iff,demand]

structure Report where
  dispatched : Bool
  designated : Bool
  directed : Bool
  form : Bool
  submitted : Bool
  established : List Clause
  matched : List Clause
  deriving Repr, DecidableEq



def examine (x : Review.Inquiry) (p : Cover) (h : History) (letter : Option Request) : Report :=
  let rs := grounds x.base p h (Review.point x.filed)
  match letter with
  | none => ⟨false,false,false,false,false,rs,[]⟩
  | some f =>
    let ok := paperwork x.base x.terms f
    let timely := Review.submitted x.base x.terms f x.filed
    ⟨sent x f,mentions f,directed x f,ok,timely,rs,
      if directed x f && ok && timely then rs else []⟩

theorem independent (x p h l) :
    (examine x p h l).established = grounds x.base p h (Review.point x.filed) := by
  cases l <;> rfl

theorem packet_only (x p q h j l) :
    let a := examine x p h l
    let b := examine x q j l
    a.dispatched = b.dispatched ∧ a.designated = b.designated ∧
    a.directed = b.directed ∧ a.form = b.form ∧ a.submitted = b.submitted := by
  cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def Presented (x : Review.Inquiry) (l : Option Request) :=
  ∃ f, l = some f ∧ directed x f = true ∧ paperwork x.base x.terms f = true ∧
    Review.submitted x.base x.terms f x.filed = true

theorem matched_iff (x p h l r) : r ∈ (examine x p h l).matched ↔
    Presented x l ∧ Ground x.base p h (Review.point x.filed) r := by
  cases l with
  | none => simp [examine,Presented]
  | some f =>
    cases d : directed x f <;> cases a : paperwork x.base x.terms f <;> cases b : Review.submitted x.base x.terms f x.filed <;>
      simp [examine,Presented,d,a,b,grounds_iff]

theorem named {x p h f r} (m : r ∈ (examine x p h (some f)).matched) :
    Sent x f ∧ p.code = f.ground ∧
    (p.code ∈ f.bodyStates ∨ ∃ a ∈ f.main.annexes, p.code ∈ a.stated) ∧
    r ∈ p.alternatives ∧ Happened x.base h (Review.point x.filed) r := by
  obtain ⟨⟨y,j,_,form,atDate⟩,_,_,_,_,code,cov,a⟩ := (matched_iff ..).mp m
  cases j
  obtain ⟨i,s,b,_,z,states,_⟩ := (form_iff ..).mp form
  obtain ⟨_,_,_,_,⟨u,_,order,eq⟩,_⟩ := (Review.submitted_iff ..).mp atDate
  have k := code.trans z
  refine ⟨⟨i,s,b,?_⟩,k,by rwa [k],cov,a⟩
  rw [eq,chosen]
  split
  · exact order
  · simp [Moment.through]




theorem inspected_iff (x : Review.Inquiry) (p : Cover) (h : History) (f : Request)
    (r : Clause) (e : Item Ledger.Payment) (t : Moment) (z : Nat × Nat × Nat)
    (old : (Trigger.compare x f e t h.c h.other (cause r)).2.2.2 = some z) :
    r ∈ (examine x p h (some f)).matched ↔ Ground x.base p h (Review.point x.filed) r := by
  change Unified.withInspection x f e t = some z at old
  obtain ⟨_,⟨ext,_⟩,_⟩ := (Unified.inspection_iff ..).mp old
  obtain ⟨_,_,a,b,c,_,_,_,_,_,_,_,_,_,_,_,_,pos,le,received,_⟩ := ext
  obtain ⟨i,fromP,toP,_,code,_⟩ := (form_iff ..).mp a
  have doc : Presented x (some f) := ⟨f,rfl,(directed_iff ..).mpr
    ⟨b,i,fromP,toP,c,code.symm,Nat.lt_of_lt_of_le pos le⟩,a,received⟩
  rw [matched_iff]
  exact ⟨And.right,fun g => ⟨doc,g⟩⟩

end Dogma.Guarantee.Call.Trigger.Fault
