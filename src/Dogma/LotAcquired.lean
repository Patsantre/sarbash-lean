import Dogma.SecuritiesSequenceJoint





set_option autoImplicit false
namespace Dogma.LotAcquired
open Cession SecurityInKind SecuritiesPerformance




structure Tariff where
  debt : Bond
  deed : Key
  currency : Key
  price : Nat
  ceiling : Nat
  perPart : Nat
  untilTime : Moment
  applicable : Evidence

abbrev Scale := Item Tariff

def taken (x : Act) : Nat :=
  match x.stage with
  | .accepted _ n => n
  | _ => 0

def priceLimit : Deed → Option Nat
  | .surety i _ => i.totalPaymentLimit
  | .lien .. => none




def inUnits (f : Case) : Case :=
  match f.cover.deed with
  | .surety i k => {f with cover := {f.cover with
      deed := .surety {i with totalPaymentLimit := none} k}}
  | .lien .. => f

def prices (f : Case) (s : Scale) (x : Act) (used : Nat) :=
  s.deal == f.original.b.deal && s.what.debt == f.original.b &&
  s.what.deed == f.grant.uid && s.what.applicable == .yes &&
  (priceLimit f.cover.deed).all (· == s.what.ceiling) &&
  x.move.date.inside s.time s.what.untilTime &&
  decide (0 < s.what.price ∧ taken x ≤ s.what.perPart ∧
    (used + x.raw.attributed) * s.what.price ≤ s.what.ceiling)

def Priced (f : Case) (s : Scale) (x : Act) (used : Nat) :=
  s.deal = f.original.b.deal ∧ s.what.debt = f.original.b ∧
  s.what.deed = f.grant.uid ∧ s.what.applicable = .yes ∧
  (∀ m, priceLimit f.cover.deed = some m → m = s.what.ceiling) ∧
  s.time.through x.move.date = true ∧ x.move.date.through s.what.untilTime = true ∧
  0 < s.what.price ∧ taken x ≤ s.what.perPart ∧
  (used + x.raw.attributed) * s.what.price ≤ s.what.ceiling

theorem prices_iff (f s x used) : prices f s x used = true ↔ Priced f s x used := by
  cases h : priceLimit f.cover.deed <;>
    simp [prices,Priced,h,Option.all,Moment.inside,and_assoc]



def timed (f : Case) (r : Right) :=
  r.terms == f.original.terms && f.born.through r.terms.due &&
  f.defaultAt.any (fun d => r.terms.due.through d)

def Timed (f : Case) (r : Right) :=
  r.terms = f.original.terms ∧ f.born.through r.terms.due = true ∧
  ∃ d, f.defaultAt = some d ∧ r.terms.due.through d = true

theorem timed_iff (f r) : timed f r = true ↔ Timed f r := by
  cases h : f.defaultAt <;> simp [timed,Timed,h,Option.any,and_assoc]

def checkPart (f : Case) (s : Scale) (t : Moment) (r : Right) (used : Nat) (x : Act) :=
  authority (inUnits f) r x && live r x f.cover.deed && termsOK f.grant.what f.cover.deed &&
  parties f r x t && (x.conforming == .yes && timed f r) && received x &&
  f.cover.unit == r.b.object && unchanged f.cover.limits r x.raw.attributed &&
  prices f s x used && decide (r.b.units + used ≤ f.original.b.units ∧
    x.raw.attributed ≤ r.b.units ∧ used + x.raw.attributed ≤ f.cover.cap)



def Facts (f : Case) (s : Scale) (t : Moment) (r : Right) (used : Nat) (x : Act) :=
  Authority (inUnits f) r x ∧ Live r x f.cover.deed ∧ TermsOK f.grant.what f.cover.deed ∧
  Parties f r x t ∧ (x.conforming = .yes ∧ Timed f r) ∧ AcceptedHere x ∧
  f.cover.unit = r.b.object ∧ Unchanged f.cover.limits r x.raw.attributed ∧
  Priced f s x used ∧ r.b.units + used ≤ f.original.b.units ∧
  x.raw.attributed ≤ r.b.units ∧ used + x.raw.attributed ≤ f.cover.cap

theorem checkPart_iff (f s t r used x) :
    checkPart f s t r used x = true ↔ Facts f s t r used x := by
  simp only [checkPart,Facts,Bool.and_eq_true,authority_iff,live_iff,termsOK_iff,timed_iff,
    parties_iff,beq_iff_eq,SecurityInKind.received_iff,unchanged_iff,prices_iff,
    decide_eq_true_eq,and_assoc]

def part (f : Case) (s : Scale) (t : Moment) (r : Right) (used : Nat) (x : Act) :=
  if checkPart f s t r used x then some (award f.cover r used x) else none

def Passes (f : Case) (s : Scale) (t : Moment) (r : Right) (used : Nat) (x : Act) (z : Award) :=
  Facts f s t r used x ∧ Effect f.cover r used x z

theorem part_iff (f s t r used x z) :
    part f s t r used x = some z ↔ Passes f s t r used x z := by
  unfold part Passes
  split
  · rename_i h
    have a := (checkPart_iff ..).mp h
    have cap := a.2.2.2.2.2.2.2.2.2.2.2
    rw [Option.some.injEq,effect_iff _ _ _ _ _ cap,and_iff_right a]
  · rename_i h
    exact iff_of_false (by simp) (fun p => h ((checkPart_iff ..).mpr p.1))

variable {f : Case} {s : Scale} {t : Moment} {r : Right} {used : Nat} {x : Act} {z : Award}

theorem extent (h : Passes f s t r used x z) :
    0 < z.share.acquired.b.units ∧ z.share.acquired.b.units = x.raw.attributed ∧
    x.raw.attributed ≤ taken x ∧ taken x ≤ x.raw.delivery.what.units ∧
    taken x ≤ s.what.perPart ∧ z.share.prior.b.units + x.raw.attributed = r.b.units ∧
    used + x.raw.attributed + z.free = f.cover.cap ∧
    (used + x.raw.attributed) * s.what.price ≤ s.what.ceiling ∧
    (z.share.prior.b.units = 0 ↔ x.raw.attributed = r.b.units) := by
  obtain ⟨⟨_,_,_,⟨⟨_,_,_,_,_,_,pd,_⟩,_⟩,_,a,_,_,pr,_,le,_⟩,_,sp,lim⟩ := h
  obtain ⟨d,n,g,_,_,_,_,_,_,_,_,_,lo,hi⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,one,money⟩ := pr
  have q : taken x = n := by simp [taken,g]
  have pos : 0 < x.raw.attributed := pd.2.2.2.2.2.2.2.1
  have qty : z.share.acquired.b.units = x.raw.attributed := by rw [sp.2.1]
  have sum := (remains _ _ _ _ sp le).1
  exact ⟨by omega,qty,by omega,by omega,one,by omega,lim,money,by omega⟩

theorem partiesAndDate (h : Passes f s t r used x z) :
    z.share.acquired = {r with b := {r.b with creditor := x.raw.delivery.what.giver, units := x.raw.attributed}} ∧
    z.share.acquired.b.creditor = f.grant.what.provider ∧
    z.share.acquired.b.creditor ≠ r.b.debtor ∧ z.share.acquired.b.creditor ≠ r.b.creditor ∧
    z.share.prior.b.creditor = x.raw.delivery.what.recipient ∧
    z.share.source = f.cover.deed.key ∧
    ∃ d k, x.stage = .accepted d (taken x) ∧ d.what.byWhom = r.b.creditor ∧
      d.what.debt = r.b.key ∧ d.what.forEvent = x.raw.delivery.uid ∧
      d.what.finalReceipt = .yes ∧ x.raw.delivery.time.through d.time = true ∧
      z.share.atDate = d.time ∧ x.known = some k ∧ d.time.through k = true ∧ k.through t = true := by
  obtain ⟨⟨_,_,_,⟨⟨⟨k,known,seen,cut⟩,_,m,_,_,_,pd,_⟩,prov,_,_,_,_,id,_⟩,_,a,_⟩,
    _,⟨old,new,src,atTime⟩,_⟩ := h
  obtain ⟨_,mk,deb,cred,ne,nd,_⟩ := m
  obtain ⟨_,_,_,_,giver,recipient,_⟩ := pd
  obtain ⟨d,n,g,_,tm,date,_,_,ev,key,who,fin,_⟩ := a
  have qty : taken x = n := by simp [taken,g]
  rw [new,old,qty]
  exact ⟨by rw [show x.raw.delivery.what.giver = x.move.next from giver],prov.symm,
    fun e => nd (deb.symm.trans e.symm),fun e => ne (cred.symm.trans e.symm),
    cred.trans recipient.symm,src.trans id.symm,d,k,g,who.trans cred.symm,
    key.trans mk.symm,ev,fin,tm,atTime.trans date.symm,
    known,date.symm ▸ seen,cut⟩

theorem providers (h : Passes f s t r used x z) :
    (x.purpose.role = .surety ∧
      z.cause = .expense (.surety f.cover.secured z.share.acquired.b.creditor) (posted x)) ∨
    (x.purpose.role = .pledger ∧
      z.cause = .expense (.pledger f.cover.secured z.share.acquired.b.creditor) (posted x)) := by
  obtain ⟨⟨auth,_,_,⟨⟨_,_,_,_,_,sup,_⟩,_⟩,_⟩,cause,sp,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,route',_⟩ := auth
  rw [cause,sp.2.1]
  cases eq : f.cover.deed <;> simp only [inUnits,eq,Route] at route' sup
  · exact .inl ⟨route'.1,by simp only [Deed.funding,sup.2.1]⟩
  · exact .inr ⟨route'.1,by simp only [Deed.funding,sup.2.1]⟩

theorem divisibility (h : Passes f s t r used x z) {k} (obj : r.b.object = .right k)
    (left : z.share.prior.b.units ≠ 0) :
    f.cover.limits.nonCashRestriction = false ∧ f.cover.limits.divisible = true ∧
    f.cover.limits.greaterBurden = false := by
  obtain ⟨_,_,_,_,_,_,_,⟨⟨_,_,_,branches⟩,_⟩,_⟩ := h.1
  rcases branches with whole | ⟨⟨_,cash⟩,_⟩ | ⟨_,ok⟩
  · exact absurd ((extent h).2.2.2.2.2.2.2.2.mpr whole) left
  · simp [obj] at cash
  · exact ok




theorem equivalent (h : Passes f s t r used x z) (room : Nat) :
    Personal.Promise.post (r.b.units * s.what.price)
      (s.what.ceiling - used * s.what.price) (x.raw.attributed * s.what.price) =
      some ⟨z.share.prior.b.units * s.what.price,z.share.acquired.b.units * s.what.price,room⟩ ↔
    (used + x.raw.attributed) * s.what.price + room = s.what.ceiling := by
  obtain ⟨_,qty,_,_,_,left,_,money,_⟩ := extent h
  rw [Personal.Promise.post_iff,qty]
  have eq := congrArg (fun n => n * s.what.price) left
  dsimp only at eq ⊢
  rw [Nat.add_mul] at eq money ⊢
  have cash (m n c : Nat) (cap : m + n ≤ c) : n + room = c - m ↔ m + n + room = c := by omega
  exact ⟨fun p => (cash _ _ _ money).mp p.2.2,fun p => ⟨eq,rfl,(cash _ _ _ money).mpr p⟩⟩



theorem intact (f : Case) (s : Scale) (t : Moment) (r : Right) (used : Nat) (u : Lot)
    (original : inUnits f = f) (whenDue : Timed f r) (pr : Priced f s u.act used)
    (asset : Title f r u.act) (tr : Transfer f r u)
    (delivered : u.record.what.units = u.act.raw.delivery.what.units)
    (paid : u.record.what.units = u.act.raw.attributed)
    (stock : used + u.act.raw.attributed ≤ f.stock.available) :
    part f s t r used u.act = step f t r used u := by
  have eq (v : Award) :
      part f s t r used u.act = some v ↔ step f t r used u = some v := by
    rw [part_iff,step_iff]
    unfold Passes Facts Due Eligible Satisfaction Within
    rw [original]
    constructor
    · rintro ⟨⟨a,_,_,p,c,g,_,l,_,b,n,lim⟩,e⟩
      exact ⟨⟨a,p,asset,tr,⟨g,c.1,delivered,paid⟩,l,b,n,lim,stock⟩,e⟩
    · rintro ⟨⟨a,p,_,_,⟨g,c,_⟩,l,b,n,lim,_⟩,e⟩
      exact ⟨⟨a,a.2.2.2.2.2.2.2.2.2.2.2.2,a.2.2.2.2.2.2.1,p,⟨c,whenDue⟩,g,asset.2.2.2.1,l,pr,b,n,lim⟩,e⟩
  cases a : part f s t r used u.act with
  | some v => exact ((eq v).mp a).symm
  | none =>
    cases b : step f t r used u with
    | none => rfl
    | some v => rw [(eq v).mpr b] at a; cases a



theorem obligation (h : Passes f s t r used x z) :
    f.cover.secured = f.original.b ∧ f.grant.what.debt = f.original.b ∧
    s.what.debt = f.original.b ∧ s.what.deed = f.grant.uid ∧
    x.raw.delivery.what.forKey = f.original.b.key ∧
    x.raw.delivery.deal = f.original.b.deal ∧ r.terms = f.original.terms ∧
    ∃ d, f.defaultAt = some d ∧ f.original.terms.due.through d = true ∧
      d.through x.raw.delivery.time = true ∧ s.time.through z.share.atDate = true ∧
      z.share.atDate.through s.what.untilTime = true := by
  obtain ⟨⟨au,_,_,⟨⟨_,_,_,_,_,_,pay,_,same⟩,_⟩,⟨_,terms,_,d,hd,due⟩,_,_,_,pr,_⟩,_,sp,_⟩ := h
  have source : f.cover.secured = f.original.b ∧ f.grant.what.debt = f.original.b ∧
      ∃ u, f.defaultAt = some u ∧ u.through x.raw.delivery.time = true := by
    cases doc : f.cover.deed <;> simp only [inUnits,doc,Authority] at au <;>
      obtain ⟨_,_,secured,_,_,_,_,debt,_,⟨u,g,_,early⟩,_⟩ := au <;>
      exact ⟨secured,debt,u,g,early⟩
  obtain ⟨secured,debt,u,g,early⟩ := source
  rw [hd,Option.some.injEq] at g
  subst u
  obtain ⟨_,original,id,_,_,start,finish,_⟩ := pr
  obtain ⟨_,_,deal,key,_⟩ := pay
  rw [secured] at same
  rw [terms] at due
  rw [sp.2.2.2]
  have keyEq := congrArg Bond.key same.symm
  have dealEq := congrArg Bond.deal same.symm
  exact ⟨secured,debt,original,id,key.trans keyEq,
    deal.trans dealEq,terms,d,hd,due,early,start,finish⟩

end Dogma.LotAcquired
