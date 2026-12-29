import Dogma.Relocation




set_option autoImplicit false
namespace Dogma.Venue.Bank

def bank (n addr : Nat) : Service := ⟨n,.branch,addr,20,n+10,n+20,20⟩
def via (os : List Service) (ex : Option Nat := none) :=
  plain (.money 1) (.bank os ex)

structure Posting where
  claim : Key
  payer : Person
  beneficiary : Person
  toBank : Nat
  toAccount : Key
  amount : Nat
  deriving Repr, DecidableEq

def bankBook (c : Case) (b : Service) (p : Posting) :=
  Foreign.cashBond c.claim && b.bankAccount != b.clientAccount &&
    p.claim == c.claim.key && p.payer == c.claim.debtor && p.beneficiary == c.claim.creditor &&
    b.client == c.claim.creditor && p.toBank == b.institution && p.toAccount == b.bankAccount &&
    decide (0 < p.amount)

def InBook (c : Case) (b : Service) (p : Posting) :=
  Foreign.cashBond c.claim = true ∧ b.bankAccount ≠ b.clientAccount ∧
    p.claim = c.claim.key ∧ p.payer = c.claim.debtor ∧ p.beneficiary = c.claim.creditor ∧
    b.client = c.claim.creditor ∧ p.toBank = b.institution ∧ p.toAccount = b.bankAccount ∧
    0 < p.amount

theorem book_iff (c : Case) (b : Service) (p : Posting) :
    bankBook c b p = true ↔ InBook c b p := by simp [bankBook,InBook,and_assoc]

def offices (c : Case) : List Service :=
  match c.category with
  | .bank os _ => os
  | _ => []



def distinct (c : Case) (b : Service) :=
  b.bankAccount != b.clientAccount &&
  (offices c).all fun z => z.institution != b.institution ||
    (b.bankAccount != z.clientAccount && z.bankAccount != b.clientAccount)

def Distinct (c : Case) (b : Service) :=
  b.bankAccount ≠ b.clientAccount ∧ ∀ z ∈ offices c, z.institution ≠ b.institution ∨
    b.bankAccount ≠ z.clientAccount ∧ z.bankAccount ≠ b.clientAccount

theorem distinct_iff (c b) : distinct c b = true ↔ Distinct c b := by
  simp [distinct,Distinct,List.all_eq_true]

def fitting (c : Case) (b : Service) :=
  distinct c b && decide (b ∈ offices c) && serves .explanation c.claim.creditor b &&
    decide (b.site ∈ answers .explanation .all false c)

def Match (c : Case) (b : Service) :=
  Distinct c b ∧ b ∈ offices c ∧ serves .explanation c.claim.creditor b = true ∧
    Legal .explanation .all false c b.site

theorem matches_iff (c : Case) (b : Service) :
    fitting c b = true ↔ Match c b := by simp [fitting,Match,distinct_iff,answers_iff,and_assoc]

theorem monetary (c b) (ok : Match c b) :
    Foreign.cashBond c.claim = true ∧ b.bankAccount ≠ b.clientAccount := by
  have bank : ∃ os k, c.category = .bank os k := by
    have mem := ok.2.1
    cases cat : c.category <;> simp [offices,cat] at mem ⊢
  exact ⟨cashAt _ _ _ c b.site (.inr bank) ((answers_iff ..).mpr ok.2.2.2),ok.1.1⟩

def byChoice (c : Case) (b : Service) (p : Posting) : Option Person :=
  if fitting c b && bankBook c b p && b.chosenBy == c.claim.creditor &&
      b.chosenBy != c.claim.debtor then some c.claim.creditor else none

theorem choice_iff (c : Case) (b : Service) (p : Posting) (a : Person) :
    byChoice c b p = some a ↔ Match c b ∧ InBook c b p ∧
    b.chosenBy = c.claim.creditor ∧ b.chosenBy ≠ c.claim.debtor ∧ c.claim.creditor = a := by
  unfold byChoice
  split
  · next h =>
    simp only [Bool.and_eq_true,matches_iff,book_iff,beq_iff_eq,bne_iff_ne] at h
    simp only [Option.some.injEq,h.1.1.1,h.1.1.2,h.2,true_and]
    exact ⟨fun e => ⟨h.1.2,h.2,e⟩,fun k => k.2.2⟩
  · next h =>
    simp only [Bool.and_eq_true,matches_iff,book_iff,beq_iff_eq,bne_iff_ne] at h
    exact ⟨(fun h => by cases h),fun ⟨a,b,c,d,_⟩ => False.elim (h ⟨⟨⟨a,b⟩,c⟩,d⟩)⟩

structure FailedReturn where
  atBank : Service
  record : Item Posting
  number : Key
  noRefund : Bool
  insolventCause : Bool
  knows : Bool
  deriving Repr, DecidableEq



def stable (m : Move) :=
  (offices m.before).all fun x => (offices m.following).all fun y =>
    x.institution != y.institution ||
      (x.bankAccount != y.clientAccount && x.clientAccount != y.bankAccount)

def Stable (m : Move) :=
  ∀ x ∈ offices m.before, ∀ y ∈ offices m.following,
    x.institution ≠ y.institution ∨
      (x.bankAccount ≠ y.clientAccount ∧ x.clientAccount ≠ y.bankAccount)

theorem stable_iff (m) : stable m = true ↔ Stable m := by
  simp [stable,Stable,List.all_eq_true]



def replaced (m : Move) (w : FailedReturn) :=
  stable m && (offices m.following).all (fun a =>
    a.institution != w.atBank.institution || a.clientAccount != w.atBank.clientAccount) &&
  (offices m.following).any (fun a =>
    fitting m.following a && a.site == m.newSite && a.institution != w.atBank.institution)

theorem switched_iff (m : Move) (w : FailedReturn) :
    replaced m w=true ↔ Stable m ∧
      (∀ a ∈ offices m.following,
        a.institution≠w.atBank.institution ∨ a.clientAccount≠w.atBank.clientAccount) ∧
      ∃ a ∈ offices m.following, Match m.following a ∧
        a.site=m.newSite ∧ a.institution≠w.atBank.institution := by
  simp [replaced,stable_iff,List.all_eq_true,List.any_eq_true,matches_iff,and_assoc]

def oldWire (m : Move) (t : Moment) (w : FailedReturn) :=
  let p := w.record.what
  let b := w.atBank
  replaced m w && fitting m.before b && b.site == m.oldSite && m.movedBy == m.before.claim.creditor &&
    w.record.deal == m.before.claim.deal && m.date.through w.record.time &&
    w.record.time.through t && p.toBank == b.institution && p.toAccount == b.clientAccount &&
    p.claim == m.before.claim.key && p.beneficiary == m.before.claim.creditor &&
    p.payer == m.before.claim.debtor && decide (0 < p.amount)

def OldWire (m : Move) (t : Moment) (w : FailedReturn) :=
  replaced m w=true ∧ Match m.before w.atBank ∧ w.atBank.site = m.oldSite ∧
    m.movedBy = m.before.claim.creditor ∧ w.record.deal = m.before.claim.deal ∧
    m.date.through w.record.time = true ∧ w.record.time.through t = true ∧
    w.record.what.toBank = w.atBank.institution ∧ w.record.what.toAccount = w.atBank.clientAccount ∧
    w.record.what.claim = m.before.claim.key ∧ w.record.what.beneficiary = m.before.claim.creditor ∧
    w.record.what.payer = m.before.claim.debtor ∧ 0 < w.record.what.amount

theorem old_iff (m : Move) (t : Moment) (w : FailedReturn) :
    oldWire m t w = true ↔ OldWire m t w := by
  simp [oldWire,OldWire,matches_iff,and_assoc]




def continuous (m : Move) (cut : Moment) :=
  m.before.claim == m.following.claim && m.before.born == m.following.born &&
  m.before.creditorHomeAtBirth == m.following.creditorHomeAtBirth &&
  m.before.born.earlier m.date && m.date.through cut

def Continuous (m : Move) (cut : Moment) :=
  m.before.claim = m.following.claim ∧ m.before.born = m.following.born ∧
  m.before.creditorHomeAtBirth = m.following.creditorHomeAtBirth ∧
  m.before.born.earlier m.date = true ∧ m.date.through cut = true

theorem continuous_iff (m cut) : continuous m cut = true ↔ Continuous m cut := by
  simp [continuous,Continuous,and_assoc]

def exposed (requireIgnorance : Bool) (m : Move) (t : Moment) (e : Extra) (w : FailedReturn) :=
  oldWire m t w && w.noRefund && w.insolventCause &&
    (!requireIgnorance || !w.knows) && continuous m t &&
    pair m.before.claim m.movedBy e.paidBy && e.addedRisk && e.danger == some w.number

theorem exposed_iff (i : Bool) (m : Move) (t : Moment) (e : Extra) (w : FailedReturn) :
    exposed i m t e w = true ↔ OldWire m t w ∧ w.noRefund = true ∧ w.insolventCause = true ∧
    (i = false ∨ w.knows = false) ∧
    Continuous m t ∧ Parties m.before.claim m.movedBy e.paidBy ∧ e.addedRisk = true ∧
    e.danger = some w.number := by
  simp [exposed,old_iff,continuous_iff,pair_iff,and_assoc]

def a := bank 100 33
def b := bank 200 34
def h := via [a]
def posting : Posting := ⟨7,10,20,100,110,100⟩
def move : Move := ⟨h,via [b],33,34,⟨8,0⟩,20,none⟩
def failure : FailedReturn :=
  ⟨a,⟨55,17,⟨9,1⟩,{posting with toAccount:=120}⟩,77,true,true,false⟩

theorem locations :
    place h = [33] ∧ place move.following = [34] ∧
    place (via [a] (some 45)) = [45] ∧
    place (via [{a with client:=10}]) = [] ∧
    place (via [{a with office:=.representation}]) = [] ∧
    answers .explanation .all false (via [{a with office:=.representation}]) = [33] ∧
    place (via [{a with office:=.unit}]) = [33] ∧
    byChoice h a posting = some 20 ∧
    byChoice (via [{a with chosenBy:=10}]) {a with chosenBy:=10} posting = none ∧
    byChoice h a {posting with toAccount:=120} = none ∧
    byChoice h a {posting with toBank:=150} = none := by decide


structure Switch where
  closed : Item Service
  opened : Item Service
  deriving Repr, DecidableEq

def newAccount (m : Move) (s : Switch) :=
  s.closed.what.chosenBy==m.movedBy && s.opened.what.chosenBy==m.movedBy &&
    (offices m.before).all (fun o => o.institution != s.opened.what.institution ||
      o.clientAccount != s.opened.what.clientAccount)
def proof (m : Move) (w : FailedReturn) (s : Switch) :=
  newAccount m s && s.closed.uid != s.opened.uid && s.closed.uid != w.record.uid && s.opened.uid != w.record.uid &&
  s.closed.deal == w.record.deal && s.opened.deal == w.record.deal &&
  s.closed.what == w.atBank && s.closed.what.client == m.movedBy &&
  s.opened.what.institution != w.atBank.institution && fitting m.following s.opened.what &&
  s.opened.what.site == m.newSite && m.before.born.earlier s.closed.time &&
  s.closed.time.earlier s.opened.time && s.opened.time == m.date &&
  s.opened.time.earlier w.record.time

def documented (m : Move) (t : Moment) (e : Extra) (w : FailedReturn) (s : Switch) :=
  proof m w s && exposed true m t e w

def Documents (m : Move) (w : FailedReturn) (s : Switch) :=
  s.closed.what.chosenBy=m.movedBy ∧ s.opened.what.chosenBy=m.movedBy ∧
  (∀ o ∈ offices m.before, o.institution≠s.opened.what.institution ∨
      o.clientAccount≠s.opened.what.clientAccount) ∧
  s.closed.uid≠s.opened.uid ∧ s.closed.uid≠w.record.uid ∧ s.opened.uid≠w.record.uid ∧
  s.closed.deal=w.record.deal ∧ s.opened.deal=w.record.deal ∧
  s.closed.what=w.atBank ∧ s.closed.what.client=m.movedBy ∧
  s.opened.what.institution≠w.atBank.institution ∧ Match m.following s.opened.what ∧
  s.opened.what.site=m.newSite ∧ m.before.born.earlier s.closed.time=true ∧
  s.closed.time.earlier s.opened.time=true ∧ s.opened.time=m.date ∧
  s.opened.time.earlier w.record.time=true

theorem proof_iff (m w s) : proof m w s=true ↔ Documents m w s := by
  simp [proof,newAccount,List.all_eq_true,Documents,matches_iff,and_assoc]

theorem documented_iff (m t e w s) : documented m t e w s=true ↔
    Documents m w s ∧ OldWire m t w ∧ w.noRefund=true ∧ w.insolventCause=true ∧
    w.knows=false ∧ Continuous m t ∧ Parties m.before.claim m.movedBy e.paidBy ∧
    e.addedRisk=true ∧ e.danger=some w.number := by
  simp [documented,proof_iff,exposed_iff,and_assoc]

theorem oldBeforeNew (m : Move) (t : Moment) (e : Extra) (w : FailedReturn) (s : Switch)
    (h : documented m t e w s=true) :
    s.closed.what=w.atBank ∧ s.opened.what.institution ≠ w.atBank.institution ∧
    s.closed.time.earlier s.opened.time=true ∧ s.opened.time.earlier w.record.time=true ∧
    w.knows=false ∧ w.noRefund=true ∧ w.insolventCause=true := by
  rw [documented,Bool.and_eq_true,exposed_iff] at h
  rcases h with ⟨p,_,nr,ins,k,_⟩
  simp only [proof,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at p
  obtain ⟨_,_,_,_,_,_,a,_,b,_,_,_,c,_,d⟩ := p
  exact ⟨a,b,c,d,k.resolve_left (by decide),nr,ins⟩

theorem separateAfter (m t e w s b p k) (h : documented m t e w s=true)
    (ok : byChoice m.following b p=some k) :
    w.record.what.toBank ≠ p.toBank ∨ w.record.what.toAccount ≠ p.toAccount := by
  obtain ⟨_,⟨g,j,_,_,_,_,_,bankId,clientId,_⟩,_⟩ := (documented_iff ..).mp h
  obtain ⟨v,⟨_,_,_,_,_,_,src,dst,_⟩,_⟩ := (choice_iff ..).mp ok
  rw [bankId,clientId,src,dst]
  rcases ((switched_iff ..).mp g).1 w.atBank j.2.1 b v.2.1 with other|roles
  · exact Or.inl other
  exact Or.inr roles.2

def papers : Switch := ⟨⟨10,17,⟨7,9⟩,a⟩,⟨11,17,⟨8,0⟩,b⟩⟩

theorem closure :
    exposed true {move with before:=via [a,b],following:=via [a,b]} ⟨10,0⟩
      (extra 10 10) failure=false ∧
    exposed true {move with following:=pay} ⟨10,0⟩ (extra 10 10) failure=false ∧
    exposed true {move with following:=via [{a with site:=34}]} ⟨10,0⟩
      (extra 10 10) failure=false ∧
    documented move ⟨10,0⟩ (extra 10 10) failure papers=true ∧
    documented move ⟨10,0⟩ (extra 10 10) failure
      {papers with closed:={papers.closed with time:=⟨9,8⟩}}=false := by decide

theorem whoOpened :
    let other := {b with chosenBy:=10}
    let wrong := {papers with opened:={papers.opened with what:=other}}
    documented {move with before:=via [a,b]} ⟨10,0⟩ (extra 10 10) failure papers=false ∧
    documented {move with following:=via [other]} ⟨10,0⟩ (extra 10 10) failure wrong=false ∧
    documented {move with before:=via [a,{b with clientAccount:=801}]}
      ⟨10,0⟩ (extra 10 10) failure papers=true := by decide

theorem old_account :
    exposed true move ⟨10,0⟩ (extra 10 10) failure = true ∧
    exposed true move ⟨10,0⟩ (extra 10 10) {failure with knows:=true} = false ∧
    exposed false move ⟨10,0⟩ (extra 10 10) {failure with knows:=true} = true ∧
    exposed false move ⟨10,0⟩ (extra 10 10) {failure with noRefund:=false} = false ∧
    exposed false move ⟨9,0⟩ (extra 10 10) failure = false ∧
    exposed false move ⟨10,0⟩ {extra 10 10 with addedRisk:=false} failure = false := by decide
end Dogma.Venue.Bank
