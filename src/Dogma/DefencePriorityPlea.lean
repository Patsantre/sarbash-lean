import Dogma.DefencePriorityOrder
import Dogma.PleaRestrictionFile
import Dogma.SuretyNewParty
import Dogma.AssumptionDefence





set_option autoImplicit false
namespace Dogma.DefencePriority
open Personal Personal.Promise Personal.Plea Personal.Plea.Bargain
open Secondary.Means (Reading)
open Obligations.Surety (DebtorPosition)

theorem originalNone (x : History) (c : Cover) (v : View) (doc : Signed.EvidenceFile)
    (s : DebtorPosition) (n : Nat) (sub : c.guaranty.route = .subsidiary) :
    Signed.answer x c v doc s n = none := by
  cases e : Signed.answer x c v doc s n with
  | none => rfl
  | some r =>
    obtain ⟨_,_,_,_,_,_,solid,_⟩ := (Signed.trial ..).mp e
    rw [sub] at solid
    contradiction

structure Change where
  original : Bond
  incoming : Person
  circles : List NewParty.Circle

structure Case where
  sale : History
  cover : Cover
  document : Signed.EvidenceFile
  statutory : Bool := false
  specialOrder : Bool := false
  transfer : Option (Item Change) := none


def atDate (f : Case) (t : Moment) : History :=
  let r := f.sale.record
  {f.sale with record := {r with atTime := t, events := r.events.filter (·.time.through t)}}

def due (f : Case) : Moment := ⟨f.sale.dueDay + 1,0⟩

def source (f : Case) : Routes.Source :=
  let i := f.cover.guaranty
  Routes.Choice.choose i.formation (i.route == .subsidiary) f.statutory

theorem source_iff (f : Case) :
    source f ≠ .regular ↔ f.statutory = true ∨
    (contract f.cover.guaranty.formation = true ∧ f.cover.guaranty.route = .subsidiary) := by
  simp only [source,Routes.Choice.choose]
  split
  · simp_all
  split <;> simp_all

def occurred (f : Case) (t : Moment) := f.transfer.filter (·.time.through t)


def reference (f : Case) (m : Item Change) : Assumption.Protection.Notice :=
  ⟨f.cover.guaranty.id,m.uid,f.cover.guaranty.surety,m.what.incoming,0,0,0⟩

def continues (f : Case) (t : Moment) :=
  match occurred f t with
  | none => true
  | some m =>
    m.deal == (money f.sale).deal && m.what.original == money f.sale &&
    m.what.incoming != m.what.original.debtor &&
    f.sale.record.terms.concluded.earlier m.time && f.cover.signed.earlier m.time &&
    m.what.circles.any (NewParty.qualifies .fixed (reference f m) m.time.day)

def Retained (f : Case) (t : Moment) :=
  ∀ m, occurred f t = some m →
    m.deal = (money f.sale).deal ∧ m.what.original = money f.sale ∧
    m.what.incoming ≠ m.what.original.debtor ∧
    f.sale.record.terms.concluded.earlier m.time = true ∧ f.cover.signed.earlier m.time = true ∧
    ∃ c ∈ m.what.circles, c.explicit = true ∧ c.security = f.cover.guaranty.id ∧
      c.transfer = m.uid ∧ c.giver = f.cover.guaranty.surety ∧ c.issued < m.time.day ∧
      ∃ xs, c.atSigning = some xs ∧ m.what.incoming ∈ xs

theorem continues_iff (f t) : continues f t = true ↔ Retained f t := by
  cases e : occurred f t <;>
    simp [continues,Retained,e,List.any_eq_true,NewParty.circle_iff,NewParty.members,
      reference,and_assoc]

def relation (f : Case) (t : Moment) (u : Suit) : Secondary.Relation :=
  let a := Routes.relationship f.cover (apparent f.sale) (source f) u
  match occurred f t with
  | none => a
  | some m => {a with debt := Cession.replace a.debt .debtor m.what.incoming, opened := m.time}

structure Filing where
  instrument : Key
  demand : Demand
  prior : Option Record



def access (f : Case) (v : Reading) (q : Filing) :=
  let t := q.demand.time
  let i := f.cover.guaranty
  let x := atDate f t
  context x && !f.specialOrder && i.route != .agreedOrder && source f != .regular &&
    continues f t && i.id == q.instrument && i.id != x.record.terms.priceKey &&
    i.id != x.record.terms.articleKey &&
    (recover f.cover (apparent x) t).any fun u =>
      q.prior.any fun w => admits v (relation f t u) (due f) w q.demand

def Eligible (f : Case) (v : Reading) (q : Filing) :=
  let t := q.demand.time
  let i := f.cover.guaranty
  let x := atDate f t
  context x = true ∧ f.specialOrder = false ∧ i.route ≠ .agreedOrder ∧
  (f.statutory = true ∨ contract i.formation = true ∧ i.route = .subsidiary) ∧
  Retained f t ∧ i.id = q.instrument ∧ i.id ≠ x.record.terms.priceKey ∧
  i.id ≠ x.record.terms.articleKey ∧
  ∃ u w, Within f.cover (apparent x) t ∧
    0 < amount (prepare f.cover (apparent x) t) x.record.terms.price ∧
    u = Suit.mk i.creditor i.surety i.id x.record.terms.priceKey (.money x.record.terms.currency)
      (amount (prepare f.cover (apparent x) t) x.record.terms.price) ∧
    q.prior = some w ∧ Open v (relation f t u) (due f) w q.demand

theorem access_iff (f v q) : access f v q = true ↔ Eligible f v q := by
  have opt {α : Type} (x : Option α) (p : α → Bool) :
      x.any p = true ↔ ∃ a, x = some a ∧ p a = true := by cases x <;> simp [Option.any]
  simp only [access,Eligible,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,beq_iff_eq,
    source_iff,continues_iff,opt,admits_iff,and_assoc]
  repeat' apply and_congr_right; intro
  constructor
  · rintro ⟨u,g,w,e,l⟩
    obtain ⟨within,pos,id⟩ := (recover_iff ..).mp g
    exact ⟨u,w,within,pos,id,e,l⟩
  · rintro ⟨u,w,within,pos,id,e,l⟩
    exact ⟨u,(recover_iff ..).mpr ⟨within,pos,id⟩,w,e,l⟩

theorem timing {f v q} (e : Eligible f v q) : (due f).earlier q.demand.time = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,g⟩ := e
  exact strictTime g



def outcome (x : History) (q : Filing) (j : View) (p : Catalogue.Writing)
    (s : DebtorPosition) (n : Nat) : Report :=
  let k := x.record.terms.articleKey
  ⟨k,n,Catalogue.entitled j p k (protection x) s,Catalogue.void j p,
    min q.demand.what.amount (x.record.terms.price - n)⟩

def answer (f : Case) (v : Reading) (q : Filing) (j : View) (s : DebtorPosition)
    (n : Nat) : Option Report :=
  if access f v q then do
    let x := atDate f q.demand.time
    let p ← Signed.inspect x f.cover f.document
    let b ← Catalogue.oppose j p x.record.terms.articleKey (protection x) s n
    some (outcome x q j p s b)
  else none

theorem answer_iff (f v q j s n r) :
    answer f v q j s n = some r ↔
    let x := atDate f q.demand.time
    Eligible f v q ∧ ∃ p, Signed.Verified x f.cover f.document p ∧
      n ≤ Catalogue.entitled j p x.record.terms.articleKey (protection x) s ∧
      r = outcome x q j p s n := by
  unfold answer
  split
  · rename_i h
    simp only [bind,Option.bind_eq_some,Signed.address,← access_iff,h,true_and]
    apply exists_congr
    intro p
    apply and_congr_right
    intro _
    unfold Catalogue.oppose
    split <;> simp_all [eq_comm (a := r)] <;> omega
  · rename_i h
    simp [← access_iff,h]

theorem posture (f v q j n) (s s' : DebtorPosition) :
    answer f v q j s n = answer f v q j s' n := rfl

def Unrestricted (f : Case) (q : Filing) :=
  Signed.Verified (atDate f q.demand.time) f.cover f.document (Signed.asText [])

def plain (f : Case) (q : Filing) (n : Nat) : Report :=
  let x := atDate f q.demand.time
  ⟨x.record.terms.articleKey,n,protection x,false,min q.demand.what.amount (x.record.terms.price-n)⟩

theorem plain_iff (f v q j s n r) (noBan : Unrestricted f q) (choice : j ≠ .personal) :
    answer f v q j s n = some r ↔
      Eligible f v q ∧ n ≤ protection (atDate f q.demand.time) ∧ r = plain f q n := by
  have h := (Signed.address ..).mpr noBan
  simp [answer_iff,← Signed.address,h]
  intro _
  cases j with
  | personal => contradiction
  | clause => exact Iff.rfl
  | combined => exact Iff.rfl


theorem exercise_iff (f v q j s n) (noBan : Unrestricted f q) (choice : j ≠ .personal)
    (pos : 0 < n) :
    (∃ r, answer f v q j s n = some r) ↔ Eligible f v q ∧
      ExchangeTime.may .with328 .explanation (reciprocal (atDate f q.demand.time)) .stop n = true := by
  simp only [plain_iff f v q j s n _ noBan choice,← exercise _ n pos]
  exact ⟨fun ⟨_,e,b,_⟩ => ⟨e,b⟩,fun ⟨e,b⟩ => ⟨_,e,b,rfl⟩⟩

def capacity (x : History) :=
  if x.exempt then 0 else x.record.terms.price - earned x

theorem amount_iff (f v q j s n r) (noBan : Unrestricted f q) (choice : j ≠ .personal) :
    answer f v q j s n = some r ↔
    let x := atDate f q.demand.time
    Eligible f v q ∧ n ≤ capacity x ∧
      r = ⟨x.record.terms.articleKey,n,capacity x,false,
        min q.demand.what.amount (x.record.terms.price - n)⟩ := by
  rw [plain_iff _ _ _ _ _ _ _ noBan choice]
  apply and_congr_right
  intro ok
  simp only [plain,capacity,reduced _ ok.1]

theorem tooEarly (f v q j s n) (e : q.demand.time.through (due f) = true) :
    answer f v q j s n = none := by
  have closed : ¬Eligible f v q := by
    intro h
    have u := timing h
    simp only [Moment.through_iff,Moment.before_iff] at u e
    omega
  simp [answer,access_iff,closed]


theorem none_iff (f v q j s n) (noBan : Unrestricted f q) (choice : j ≠ .personal) :
    answer f v q j s n = none ↔ ¬ Eligible f v q ∨
      (Eligible f v q ∧ capacity (atDate f q.demand.time) < n) := by
  by_cases e : Eligible f v q
  · cases h : answer f v q j s n with
    | none =>
      have over : capacity (atDate f q.demand.time) < n := by
        apply Nat.lt_of_not_le
        intro b
        have ok := (amount_iff f v q j s n _ noBan choice).mpr ⟨e,b,rfl⟩
        rw [h] at ok
        contradiction
      simp [e,over]
    | some r =>
      have ok := ((amount_iff _ _ _ _ _ _ _ noBan choice).mp h).2.1
      simp [e,Nat.not_lt_of_ge ok]
  · simp [answer,access_iff,e]




theorem afterAccess (f v q j s n r) (e : Eligible f v q)
    (original : occurred f q.demand.time = none)
    (full : q.demand.what.amount = f.sale.record.terms.price) :
    answer f v q j s n = some r ↔
    Signed.answer (atDate f q.demand.time) (Routes.Choice.selected f.cover .regular)
      j f.document s n = some r := by
  let x := atDate f q.demand.time
  let c := Routes.Choice.selected f.cover .regular
  let u := suit (prepare f.cover (apparent x) q.demand.time) (.money x.record.terms.currency)
    (amount (prepare f.cover (apparent x) q.demand.time) x.record.terms.price)
  have saved := e
  obtain ⟨valid,_,_,_,_,_,price,article,_,_,cov,pos,identity,_,g⟩ := e
  have sim : recover c (apparent x) x.record.atTime = some u :=
    (recover_iff ..).mpr ⟨cov,pos,rfl⟩
  have cert (w : Catalogue.Writing) : Signed.Verified x c f.document w ↔
      Signed.Verified x f.cover f.document w := by cases f.document <;> exact Iff.rfl
  have le := g.2.2.2.1
  simp only [relation,original,identity] at le
  have eq : q.demand.what.amount = u.qty := by
    apply Nat.le_antisymm le
    rw [full]
    exact Nat.min_le_left _ _
  rw [answer_iff,Signed.trial]
  simp only [saved,true_and]
  apply exists_congr
  intro p
  rw [cert]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨u,sim,b,valid,rfl,price,article,?_⟩
    unfold outcome
    rw [eq]
  · rintro ⟨y,k,b,_,_,_,_,h⟩
    have id : y = u := Option.some.inj (k.symm.trans sim)
    subst y
    refine ⟨b,?_⟩
    unfold outcome
    rw [eq]
    exact h

end Dogma.DefencePriority
