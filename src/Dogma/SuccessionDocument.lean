import Dogma.SuccessionOrderDemand






set_option autoImplicit false
namespace Dogma.SuccessionOrder.Document
open Personal Personal.Promise ContinuationThing Secondary.Means
open Obligations.Surety (Route)

structure Copy where
  number : Key
  signedBy : Person
  forCreditor : Person
  start : Nat
  order : Route
  ceiling : Option Nat
  initial : Bond
  deriving DecidableEq

def valid (c : Copy) (h : History) : Bool :=
  c.number == h.deed.id && c.signedBy == h.deed.surety &&
  c.forCreditor == h.deed.creditor && c.start == h.deed.effectiveFrom &&
  c.order == h.deed.route && c.ceiling == h.deed.totalPaymentLimit &&
  c.initial == h.i.file.payment.secured && c.initial == h.original &&
  c.initial == h.subject && h.deed.debtor == c.initial.debtor &&
  c.forCreditor == c.initial.creditor

def Original (c : Copy) (h : History) :=
  c.number = h.deed.id ∧ c.signedBy = h.deed.surety ∧
  c.forCreditor = h.deed.creditor ∧ c.start = h.deed.effectiveFrom ∧
  c.order = h.deed.route ∧ c.ceiling = h.deed.totalPaymentLimit ∧
  c.initial = h.i.file.payment.secured ∧ c.initial = h.original ∧
  c.initial = h.subject ∧ h.deed.debtor = c.initial.debtor ∧
  c.forCreditor = c.initial.creditor

theorem valid_iff (c h) : valid c h = true ↔ Original c h := by
  simp [valid,Original,and_assoc]

theorem sameDebt {c h} (a : Original c h) :
    h.i.file.payment.secured = h.original ∧
    {h.i.file.payment.secured with units := h.original.units} = h.original ∧
    h.i.file.payment.secured = h.subject := by
  obtain ⟨_,_,_,_,_,_,u,v,w,_⟩ := a
  rw [← u,← v,← w]
  exact ⟨rfl,rfl,rfl⟩

theorem unique {c d h} (a : Original c h) (b : Original d h) : c = d := by
  cases c; cases d
  simp only [Original] at a b
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := a
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := b
  rfl

def review (c : Copy) (h : History) :=
  if valid c h then status h else none

theorem review_iff (c h r f) : review c h = some (r,f) ↔
    Original c h ∧ r = c.order ∧ Meaning h f := by
  by_cases a : valid c h = true
  · have e := ((valid_iff ..).mp a).2.2.2.2.1
    rw [review,if_pos a,status_iff,e,and_iff_right ((valid_iff ..).mp a)]
  · simp [review,a,← valid_iff]

def decideCase (c : Copy) (h : History) (v : Valuation) (p : Option Paper) (r : Reading) (n : Nat) :=
  if valid c h then some (evaluate h v p r n) else none

theorem decision_iff (c h v p r n b) :
    decideCase c h v p r n = some b ↔ Original c h ∧ Describes h v p r n b := by
  simp only [decideCase,← evaluate_iff,← valid_iff]
  split <;> simp_all

def file (c : Copy) (h : History) (v : Valuation) (p : Option Paper) (w : Routes.Check) (n : Nat) :=
  if valid c h then present h v p w n else none

theorem claim_iff (c h v p w n u) :
    file c h v p w n = some u ↔ Original c h ∧ Permissible h v p w n u := by
  simp only [file,← present_iff,← valid_iff]
  split <;> simp_all

theorem agrees (c h v p r n b) (ok : decideCase c h v p r n = some b) :
    b.together = file c h v p (.together r) n ∧
    b.firstOnly = file c h v p .firstOnly n ∧
    review c h = b.position.map (b.route, ·) := by
  unfold decideCase at ok
  split at ok
  next yes =>
    cases Option.some.inj ok
    simp only [file,review,if_pos yes]
    exact ⟨rfl,rfl,rfl⟩
  contradiction

theorem passed {c h r z} (a : review c h = some (r,.live z)) :
    z.original = c.initial ∧ z.instrument = c.number ∧ z.surety = c.signedBy ∧
    z.current = {c.initial with debtor:=z.party.now, units:=z.left} ∧
    0 < z.left ∧ h.first + z.upon = c.initial.units ∧ h.last z.party + z.left = z.upon ∧
    (∀ x ∈ h.xs.later, x.what.giver = z.party.now ∧ z.party.since.through x.time = true) := by
  obtain ⟨u,_,t,j⟩ := (review_iff ..).mp a
  have k := conserved ((inspect_iff ..).mpr t)
  obtain ⟨i,s,_,_,_,_,_,b,d,_⟩ := u
  obtain ⟨_,_,o,y,p,_⟩ := t
  rw [d] at *
  exact ⟨k.1,y.trans i.symm,p.trans s.symm,k.2.1,j,k.2.2.2.1,k.2.2.2.2.1,k.2.2.2.2.2.2⟩

theorem audit {c h v p w n u} (a : file c h v p w n = some u) :
    ∃ z, review c h = some (c.order,.live z) ∧
      u.k = c.forCreditor ∧ u.p = c.signedBy ∧ u.instrument = c.number ∧
      u.principal = c.initial.key ∧ u.qty = n ∧ 0 < n ∧ Due h := by
  obtain ⟨f,d⟩ := (claim_iff ..).mp a
  obtain ⟨z,e,m,k,s,i,l,q,j,_⟩ := liveRequired ((present_iff ..).mpr d)
  have b := (review_iff ..).mpr ⟨f,rfl,((status_iff ..).mp e).2⟩
  obtain ⟨o,y,t,_⟩ := passed b
  have cc := f.2.2.2.2.2.2.2.2.2.2
  exact ⟨z,b,by rw [k,o,cc],s.trans t,i.trans y,by rw [l,o],q,j,m⟩

theorem exclude {h : History} (c : Copy) (bad : h.i.file.payment.secured ≠ h.original) :
    review c h = none ∧ (∀ v p r n, decideCase c h v p r n = none) ∧
      ∀ v p w n, file c h v p w n = none := by
  have a : ¬valid c h = true := fun t => bad (sameDebt ((valid_iff ..).mp t)).1
  simp [review,decideCase,file,a]

end Dogma.SuccessionOrder.Document
