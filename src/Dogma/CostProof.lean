import Dogma.CostProofInput



set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.CostProof
open Shares (Part Units)
open Rights (Expense Another)

def checked (r : Reading) (x : File) (e : Option Expense) :=
  let z := x.slice r e
  Rights.valid z && Pay.steady z x.seen x.refunds

def Checked (r : Reading) (x : File) (e : Option Expense) :=
  Rights.Valid (x.slice r e) ∧ Pay.Stable (x.slice r e) x.seen x.refunds

theorem checked_iff (r x e) : checked r x e = true ↔ Checked r x e := by
  simp only [checked,Checked,Bool.and_eq_true,Rights.approved,Pay.current]

def verify (r : Reading) (x : File) :=
  x.order.j.way == .self && x.joined && checked r x none &&
  (x.expenses r.view).all (fun a => checked r x (some a))

def Certified (r : Reading) (x : File) :=
  x.order.j.way = .self ∧ x.Joined ∧ Checked r x none ∧
  ∀ i ∈ x.bills, ∀ c ∈ x.charges, c.invoiceKey = i.what.key →
    Checked r x (some (x.line r.view i c))

theorem each_iff (r x) :
    (∀ a ∈ File.expenses x r.view, Checked r x (some a)) ↔
    ∀ i ∈ x.bills, ∀ c ∈ x.charges, c.invoiceKey = i.what.key →
      Checked r x (some (x.line r.view i c)) := by
  constructor
  · intro f i hi c hc k
    exact f _ ((File.expenses_iff ..).mpr ⟨i,hi,c,hc,k,rfl⟩)
  intro f a h
  obtain ⟨i,hi,c,hc,k,rfl⟩ := (File.expenses_iff ..).mp h
  exact f i hi c hc k

theorem verify_iff (r x) : verify r x = true ↔ Certified r x := by
  simp only [verify,Certified,Bool.and_eq_true,beq_iff_eq,File.joined_iff,
    List.all_eq_true,checked_iff,and_assoc,each_iff]

theorem work (r x) (h : Certified r x) :
    let k := x.order
    Finished k.rule x.deadline k.c k.j k.scale k.opening x.finish x.assessed ∧
    x.finish.what.worker = k.c.q.debt.creditor ∧
    k.j.orderedBy = k.c.q.debt.creditor ∧ k.j.amount = 0 ∧
    ∀ e ∈ k.c.history, e.time.through x.assessed = true →
      ¬Qualifies k.c.q.debt (creditedAs k.c.q.debt e) := by
  have v := h.2.2.1.1.2.1
  obtain ⟨miss,q⟩ := (Bool.and_eq_true ..).mp v
  have done : Billing.finished x.order x.deadline x.finish x.assessed = true :=
    ((Bool.and_eq_true ..).mp q).1
  have f := (actual ..).mp done
  have a := f.1.1
  have buyer := a.2.2.2.2.2.2.2.1
  have who := f.2.2.2.2.2.2.2.1
  exact ⟨f,by simpa [worker,h.1,buyer] using who,buyer,
    a.2.1.2.2.2.2.2.2.2.2.2 h.1,(Rights.noReceipt ..).mp miss⟩



theorem charge_iff (x : File) (v i c n) :
    Billing.amount v x.order (x.cost i c) x.assessed = some n ↔
    Billing.Sound x.order (x.cost i c) x.assessed ∧
    ∃ p, Received (Billing.owed i) x.assessed (Billing.present (x.cost i c) x.assessed) p ∧
      min (if v = .binding then i.what.amount else p) c.necessary - c.saved = n := by
  simp only [Billing.cost,← received_iff,Billing.base,Billing.used,File.cost]
  simp

theorem priced (r x) (h : Certified r x) (i) (hi : i ∈ x.bills) (c)
    (hc : c ∈ x.charges) (key : c.invoiceKey = i.what.key) :
    let a := x.line r.view i c
    i.what.charged = x.order.c.q.debt.creditor ∧ i.what.materials = true ∧
    EventKeys.Unique a.pieces ∧ Billing.amount r.view x.order a.cost x.assessed =
      some a.pieces.length := by
  have z := (h.2.2.2 i hi c hc key).1.2.2.2.1 _ rfl
  have f := ((Billing.cost ..).mp z.1).1.2.1
  obtain ⟨_,_,_,_,_,_,buyer,_,_,_,_,_,_,_,m⟩ := f
  refine ⟨buyer.trans (work r x h).2.2.1,?_,z.2,z.1⟩
  rcases m with ⟨_,u,_⟩|⟨_,p⟩
  · simp only [File.slice,h.1] at u
  exact p



theorem payment (r x) (h : Certified r x) (w) (hw : w ∈ x.wires) :
    ∃ i ∈ x.bills, ∃ c ∈ x.charges, c.invoiceKey = i.what.key ∧ w.invoiceUid = i.uid ∧
      w.transfer.time.through x.assessed = true ∧
      i.time.earlier w.transfer.time = true ∧ Qualifies (Billing.owed i) w.transfer := by
  obtain ⟨i,hi,key⟩ := h.2.1.2.2.2.2.2.1 w hw
  obtain ⟨c,hc,k⟩ := h.2.1.2.2.2.1 i hi
  have s := h.2.2.2 i hi c hc k
  have p : w.transfer ∈ x.transfers i :=
    List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,(beq_iff_eq ..).mpr key⟩,rfl⟩
  have d := s.2.2.2.2.2 _ rfl w.transfer
    (List.mem_filter.mpr ⟨p,(List.mem_filter.mp hw).2⟩)
  have a := (priced r x h i hi c hc k).2.2.2
  have b := ((Billing.cost ..).mp a).1.2.2.2.2.2.2.1 w.transfer (List.mem_filter.mpr ⟨p,d⟩)
  exact ⟨i,hi,c,hc,k,key,d,b.2.2⟩

def material (a : Expense) : Part := ⟨a.cost.claim,a.pieces⟩
def harm (a : Another) : Part := ⟨a.loss.id,a.pieces⟩

def parts (r : Reading) (x : File) (b : Bool) : List Part :=
  (if r.basis = .specific ∨ b = true then (x.expenses r.view).map material else []) ++
  (if b then (x.others r.labor).map harm else [])

def Entitled (r : Reading) (x : File) (b : Bool) (d : Part) :=
  ((r.basis = .specific ∨ b = true) ∧
    ∃ i ∈ x.bills, ∃ c ∈ x.charges, c.invoiceKey = i.what.key ∧
      d = material (x.line r.view i c)) ∨
  (b = true ∧ ∃ a ∈ x.others r.labor, d = harm a)

theorem part_iff (r x b d) : d ∈ parts r x b ↔ Entitled r x b d := by
  have first : d ∈ (x.expenses r.view).map material ↔
      ∃ i ∈ x.bills, ∃ c ∈ x.charges, c.invoiceKey = i.what.key ∧
        d = material (x.line r.view i c) := by
    rw [List.mem_map]
    constructor
    · rintro ⟨a,q,rfl⟩
      obtain ⟨i,m,c,n,k,rfl⟩ := (File.expenses_iff ..).mp q
      exact ⟨i,m,c,n,k,rfl⟩
    rintro ⟨i,m,c,n,k,rfl⟩
    exact ⟨_,(File.expenses_iff ..).mpr ⟨i,m,c,n,k,rfl⟩,rfl⟩
  have second : d ∈ (x.others r.labor).map harm ↔
      ∃ a ∈ x.others r.labor, d = harm a := by
    simp only [List.mem_map,@eq_comm Part _ d]
  cases b <;> cases h : r.basis <;>
    simp [parts,Joint.append,h,Entitled,first,second]

theorem units_iff (r x b n) :
    n ∈ Shares.covered (parts r x b) ↔ ∃ d, Entitled r x b d ∧ n ∈ d.pieces := by
  simp only [Shares.eligible,part_iff]



def center (r : Reading) (x : File) := x.slice r (x.expenses r.view).head?

def Applies (r : Reading) (x : File) (b : Bool) (p : Pay.Applied) :=
  x.assessed.earlier p.paid.time = true ∧ p.paid.uid ∉ Pay.used (center r x) ∧
  p.paid.what.units = p.pieces.length ∧ EventKeys.Unique p.pieces ∧
  ∃ d, Entitled r x b d ∧ Qualifies (Pay.debt (center r x) d) p.paid ∧
    ∀ n ∈ p.pieces, n ∈ d.pieces

def Journal (r : Reading) (x : File) (b : Bool) :=
  Trace.Admissible (Pay.money x.paid) ∧ ∀ p ∈ x.paid, Applies r x b p

theorem journal_iff (r x b) :
    Pay.compatible (center r x) (parts r x b) x.paid = true ↔ Journal r x b := by
  simp only [Pay.compatible,Pay.coversPart,Pay.matchesPart,Journal,Applies,Trace.ordered_iff,
    Bool.and_eq_true,List.all_eq_true,List.any_eq_true,direct_iff,part_iff,EventKeys.distinct_iff,
    decide_eq_true_eq,beq_iff_eq,and_assoc]
  rfl

def answers (r : Reading) (x : File) : List (Bool × Pay.Result) :=
  if verify r x then
    (x.liable.options.filter fun b => Pay.compatible (center r x) (parts r x b) x.paid).map
      fun b => (b,Pay.statement (parts r x b) x.paid)
  else []

theorem answers_iff (r x b z) : (b,z) ∈ answers r x ↔
    Certified r x ∧ x.liable.allows b = true ∧ Journal r x b ∧
    Pay.statement (parts r x b) x.paid = z := by
  cases e : verify r x <;> simp only [answers,e,← verify_iff,Bool.false_eq_true,if_false,if_true]
  · simp
  simp only [List.mem_map,List.mem_filter,Evidence.option_iff,journal_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨b,⟨p,q⟩,rfl,h⟩; exact ⟨True.intro,p,q,h⟩
  rintro ⟨_,p,q,h⟩; exact ⟨b,⟨p,q⟩,rfl,h⟩

theorem parties (r x b z) (h : (b,z) ∈ answers r x) (d) (hd : d ∈ parts r x b) :
    let debt := Pay.debt (center r x) d
    let src := x.order.c.q.debt
    Entitled r x b d ∧ debt.debtor = src.debtor ∧ debt.creditor = src.creditor ∧
    debt.source = src.key ∧ debt.object = .money x.order.c.unit ∧
    debt.units = d.pieces.length ∧ debt.debtor ≠ debt.creditor := by
  have a := (work r x ((answers_iff ..).mp h).1).1.1.1
  exact ⟨(part_iff ..).mp hd,rfl,rfl,rfl,rfl,rfl,a.2.2.2.1⟩

private theorem dropKey (a b m n : Key) (ks : List Key)
    (u : EventKeys.Unique (a::b::m::n::ks)) : EventKeys.Unique (b::m::ks) := by
  cases u with
  | add _ u =>
    cases u with
    | add p u =>
      cases u with
      | add q u =>
        cases u with
        | add _ u =>
          simp only [List.mem_cons,not_or] at p q
          exact .add (by simp [p.1,p.2.2]) (.add q.2 u)


theorem erase (r x a) (ok : Checked r x (some a)) : Checked r x none := by
  obtain ⟨⟨rule,support,keys,_,others⟩,date,ord,cross,priorOk,_⟩ := ok
  obtain ⟨miss,done⟩ := (Bool.and_eq_true ..).mp support
  refine ⟨⟨rule,(Bool.and_eq_true ..).mpr ⟨miss,?_⟩,?_,?_,others⟩,
    date,ord,cross,?_,?_⟩
  · exact (Bool.and_eq_true ..).mpr ⟨((Bool.and_eq_true ..).mp done).1,rfl⟩
  · exact dropKey a.cost.claim _ _ a.cost.invoice.what.key _ keys
  · intro e h; cases h
  · intro e k
    rcases priorOk e k with p|⟨u,p⟩
    · exact .inl p
    refine .inr ⟨?_,p⟩
    simp only [Pay.used,File.slice,List.mem_cons,Joint.append,List.not_mem_nil,
      not_or] at u ⊢
    exact ⟨u.1,u.2.1,by simp⟩
  · intro e h; cases h



theorem single_iff (r x a b z) (one : File.expenses x r.view = [a]) :
    (b,z) ∈ answers r x ↔ x.order.j.way = .self ∧ x.Joined ∧
      (b,z) ∈ Pay.answers r.basis (x.slice r (some a)) x.refunds x.seen := by
  have s : parts r x b = Rights.portions r.basis (x.slice r (some a)) b := by
    simp only [parts,one,Rights.portions,Rights.costPart,File.slice,List.map]
    rfl
  have j : center r x = x.slice r (some a) := by simp [center,one]
  rw [answers_iff,Pay.rights,← journal_iff,j,s,Pay.journal,Certified,← each_iff,one]
  constructor
  · rintro ⟨⟨f,g,_,all⟩,m,k,p⟩
    have e := all a (by simp)
    exact ⟨f,g,e.2,e.1,m,k,p⟩
  rintro ⟨f,g,safe,valid,m,k,p⟩
  have e : Checked r x (some a) := ⟨valid,safe⟩
  refine ⟨⟨f,g,erase r x a e,?_⟩,m,k,p⟩
  intro d hd
  simp at hd
  subst d
  exact e

theorem single (r x a b z) (ok : Certified r x) (one : x.expenses r.view = [a]) :
    (b,z) ∈ answers r x ↔
    (b,z) ∈ Pay.answers r.basis (x.slice r (some a)) x.refunds x.seen := by
  rw [single_iff r x a b z one]
  simp only [ok.1,ok.2.1,true_and]

end Dogma.Redress.Replacement.Repair.CostProof
