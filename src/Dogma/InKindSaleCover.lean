import Dogma.InKindSale
import Dogma.PromiseLossSize
import Dogma.Redress

set_option autoImplicit false





namespace Dogma.Cession.InKindSale
open Personal.Promise (Suit Within recover)
open Personal.Promise.Natural (damage unpriced)

structure Paper where
  id : Key
  signer : Person
  contract : Deal
  object : Object
  units : Nat
  text : Warranty.Cover
  includesLoss : Bool
  deriving DecidableEq, Repr




def linked (f : File) (p : Paper) :=
  let m := f.sale.m
  let b := debt f
  Warranty.bound m {p.text with surety := m.old} &&
    p.text.surety == p.signer && p.signer != m.debtor && p.signer != m.next &&
    p.contract == f.sale.contract && p.object == b.object && p.units == b.units &&
    p.text.source == b.source && p.text.basis == b.basis

def Linked (f : File) (p : Paper) : Prop :=
  p.text.forWhom = f.sale.m.debtor ∧ p.text.owedTo = f.sale.m.next ∧
  p.text.secured = f.sale.m.key ∧ p.text.deal = f.sale.m.deal ∧
  p.text.transfer = f.sale.m.id ∧ p.text.effective = true ∧
  p.text.surety = p.signer ∧ p.signer ≠ f.sale.m.debtor ∧ p.signer ≠ f.sale.m.next ∧
  p.contract = f.sale.contract ∧ p.object = (debt f).object ∧ p.units = (debt f).units ∧
  p.text.source = (debt f).source ∧ p.text.basis = (debt f).basis

theorem linked_iff (f p) : linked f p = true ↔ Linked f p := by
  simp [linked,Linked,Warranty.bound,and_assoc]

theorem former_iff (f p) (h : Linked f p) :
    Warranty.bound f.sale.m p.text = true ↔ p.signer = f.sale.m.old := by
  obtain ⟨a,b,c,d,e,g,j,_⟩ := h
  simp [Warranty.bound,a,b,c,d,e,g,j]

def breachTime (f : File) : Moment := ⟨(due f).day + 1,0⟩

def principal (f : File) : Personal.File :=
  ⟨debt f,f.sale.m.date,if failed f then some (breachTime f) else none⟩

def cover (f : File) (p : Paper) : Personal.Promise.Cover :=
  let c := p.text
  let i : Personal.Instrument :=
    {id := p.id, debtor := c.forWhom, creditor := c.owedTo, surety := c.surety,
     formation := .writtenAgreement, effectiveFrom := f.sale.m.date.day,
     scope := .specified c.secured, totalPaymentLimit := some c.cap,
     activeOn := fun _ => c.effective, covers := fun k => k == .damages && p.includesLoss}
  ⟨i,.keys [c.secured],[debt f],[c.deal],f.sale.m.date,0⟩

theorem time (f) (h : Admissible f) (u : Breach f) :
    f.sale.m.date.through (breachTime f) = true ∧
    (breachTime f).through f.cut = true ∧ f.sale.m.date.through f.cut = true ∧
    f.sale.m.date.day ≤ f.cut.day := by
  have a := h.2.2.2.2.1
  have b := u.1
  simp only [breachTime,Moment.through_iff] at a ⊢
  omega

theorem within (f p n) (h : Admissible f) (j : Linked f p) :
    Within (cover f p) (damage (principal f) p.text.currency n) f.cut ↔
    Breach f ∧ p.includesLoss = true := by
  have ⟨_,_,hc,hd,_⟩ := bearer f h
  have a := (Exchange.formed_iff ..).mp ((Bool.and_eq_true ..).mp h.1).1
  have key : (debt f).key = f.sale.m.key := a.2.1.2.1
  have sep := a.2.1.2.2.2.2.2.1
  obtain ⟨d,k,r,_,_,eff,s,sd,sk,_⟩ := j
  constructor
  · intro z
    obtain ⟨_,_,_,⟨x,v,_⟩,_,_,_,c,_⟩ := z
    have bad : failed f = true := by
      cases w : failed f <;> simp [damage,principal,w] at v ⊢
    exact ⟨(failed_iff f).mp bad,by simpa [cover,damage] using c⟩
  · rintro ⟨bad,incl⟩
    have ⟨born,passed,signed,active⟩ := time _ h bad
    have same := (failed_iff f).mpr bad
    simp [Within,cover,damage,principal,same,Personal.Founded,Personal.Defined,
      Personal.contract,Personal.included,Personal.agreed,Personal.related,Personal.refers,
      Personal.Promise.Basis,hd,hc,key,sep,Ne.symm sep,sd,sk,Ne.symm sd,Ne.symm sk,
      eff,s,d,k,r,active,signed,born,passed,incl,List.isEmpty]

def suit (f : File) (p : Paper) (n : Nat) : Suit :=
  ⟨f.sale.m.next,p.signer,p.id,f.sale.m.key,.money p.text.currency,min n p.text.cap⟩

theorem recover_iff (f p n r) (h : Admissible f) (j : Linked f p) :
    recover (cover f p) (damage (principal f) p.text.currency n) f.cut = some r ↔
    Breach f ∧ p.includesLoss = true ∧ 0 < n ∧ 0 < p.text.cap ∧ r = suit f p n := by
  have a := (Exchange.formed_iff ..).mp ((Bool.and_eq_true ..).mp h.1).1
  have key : (debt f).key = f.sale.m.key := a.2.1.2.1
  have creditor := j.2.1
  have signer := j.2.2.2.2.2.2.1
  rw [Personal.Promise.recover_iff,within _ _ _ h j]
  have lt : 0 < min n p.text.cap ↔ 0 < n ∧ 0 < p.text.cap := by omega
  simp [Personal.Promise.amount,Personal.Promise.prepare,cover,damage,principal,
    creditor,signer,key,lt,suit,and_assoc]

theorem monetary_iff (f p) (h : Admissible f) (j : Linked f p) :
    unpriced (cover f p) (principal f) f.cut p.text.currency = .unknown ↔
      Breach f ∧ p.includesLoss = true ∧ 0 < p.text.cap := by
  rw [Personal.Promise.Natural.sensitivity]
  constructor
  · intro u
    obtain ⟨r,hr⟩ := u.2 1 (by decide)
    obtain ⟨a,b,_,c,_⟩ := (recover_iff _ _ _ _ h j).mp hr
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    constructor
    · cases e : recover (cover f p) (damage (principal f) p.text.currency 0) f.cut with
      | none => rfl
      | some r => exact False.elim (Nat.lt_irrefl 0 ((recover_iff _ _ _ _ h j).mp e).2.2.1)
    · intro n pos
      exact ⟨_,(recover_iff _ _ _ _ h j).mpr ⟨a,b,pos,c,rfl⟩⟩



def incident (f : File) : Redress.Incident :=
  ⟨debt f,breachTime f,if failed f then
    (if count f.goods = 0 then .missing else .defective) else .none⟩

theorem incident_iff (f) : (incident f).kind ≠ .none ↔ Breach f := by
  rw [← failed_iff]
  cases w : failed f <;> simp [incident,w] <;> split <;> decide



def proven (f : File) (p : Paper) (l : Redress.Loss) (basis : Bool) :=
  l.currency == p.text.currency && l.id != f.sale.priceKey &&
    (Redress.consequence (incident f) f.cut l basis).isSome

def Proven (f : File) (p : Paper) (l : Redress.Loss) (basis : Bool) :=
  l.currency = p.text.currency ∧ l.id ≠ f.sale.priceKey ∧
  Breach f ∧ l.atTime.inside (breachTime f) f.cut = true ∧ l.deal = (debt f).deal ∧
  l.obligation = (debt f).key ∧ l.victim = (debt f).creditor ∧
  l.responsibleFor = (debt f).debtor ∧ l.linked = true ∧ 0 < l.units ∧
  basis = true ∧ l.id ≠ (debt f).key

theorem proven_iff (f p l basis) : proven f p l basis = true ↔ Proven f p l basis := by
  simp only [proven,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Option.isSome_iff_exists,
    Redress.cause,Redress.Interest,incident_iff,Proven,and_assoc]
  simp [incident]

end Dogma.Cession.InKindSale
