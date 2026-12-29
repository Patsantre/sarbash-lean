import Dogma.Substitute
import Dogma.Origins
import Dogma.Distinct





set_option autoImplicit false
namespace Dogma.Substitute.Receipt

structure Arrival where
  dispatched : Item Delivery
  agreement : Key
  receipt : Item Delivery
  deriving Repr, DecidableEq

structure File where
  offer : Terms
  library : List Terms
  votes : List Origin.Consent
  trace : Arrival
  domestic : Bool
  deriving Repr, DecidableEq

def meeting (f : File) : Origin.Assembly :=
  ⟨f.offer.d,f.offer.k,[],f.offer.key,f.votes⟩

def matchesReceipt (r : Arrival) :=
  r.dispatched.uid == r.receipt.uid && r.dispatched.deal == r.receipt.deal &&
    r.dispatched.what == r.receipt.what && r.dispatched.time.through r.receipt.time

def records (f : File) :=
  (f.library.filter (fun o => o.key==f.offer.key))==[f.offer] &&
    Origin.concord (meeting f) && Many.distinct (f.votes.map Origin.Consent.actor) &&
    f.votes.all (fun s => decide (s.actor ∈ (meeting f).people)) &&
    f.offer.both && f.offer.intent == .substitute && !f.offer.title &&
    matchesReceipt f.trace

def episode (f : File) : Episode :=
  ⟨f.offer,f.trace.agreement,f.trace.receipt,true,none⟩


def read (b : Bond) (f : File) (t : Moment) : Option Bool :=
  if records f && eligible f.offer.asset then some (ends b (episode f) t)
  else none

theorem exact (b f t) :
    read b f t=some true ↔ records f=true ∧ Mutual b f.offer t ∧ Given b (episode f) t := by
  have h : records f=true → (episode f).terms.intent=.substitute := by
    simp only [records,Bool.and_eq_true,beq_iff_eq]
    exact fun v => v.1.1.2
  by_cases a : records f=true
  · have j := by_substitute b (episode f) t (h a)
    have p : Given b (episode f) t → eligible f.offer.asset=true :=
      fun x => (eligible_iff ..).mpr x.2.2.2.2.2.2.1
    cases he : eligible f.offer.asset
    · simp [read,a,he]
      exact fun _ g => Bool.false_ne_true (he.symm.trans (p g))
    · simp [read,a,he,j,show (episode f).terms=f.offer from rfl]
  · simp [read,a]

theorem firstMoment {b f t} (h : read b f t=some true) (u : Moment) :
    read b f u=some true ↔ f.trace.receipt.time.through u=true := by
  obtain ⟨v,m,g⟩ := (exact ..).mp h
  obtain ⟨l,d,p,k,n,_,y⟩ := m
  obtain ⟨q,i,w,r,s,z,ty,c,pos,eq,started,_,_⟩ := g
  have nt : f.offer.title=false := by
    simp only [records,Bool.and_eq_true,Bool.not_eq_true] at v
    simpa using v.1.2
  rw [exact]
  constructor
  · rintro ⟨_,_,a⟩
    exact a.2.2.2.2.2.2.2.2.2.2.2.1
  intro cut
  have before : f.offer.atTime.through f.trace.receipt.time=true := started
  have atCut : f.offer.atTime.through u=true := by
    simp only [Moment.through_iff] at before cut ⊢
    omega
  exact ⟨v,⟨l,d,p,k,n,atCut,y⟩,q,i,w,r,s,z,ty,c,pos,eq,started,cut,
    by simp [Vested,episode,nt]⟩

theorem original {b f t} (h : read b f t=some true) :
    Origin.Agreed (meeting f) ∧
    f.trace.dispatched.what=f.trace.receipt.what ∧
    f.trace.dispatched.time.through f.trace.receipt.time=true ∧
    f.trace.receipt.what.giver=b.debtor ∧ f.trace.receipt.what.recipient=b.creditor ∧
    f.trace.receipt.what.object=f.offer.asset ∧ f.trace.receipt.what.units=f.offer.count := by
  obtain ⟨v,_,_,_,_,_,s,z,_,c,_,eq,_⟩ := (exact ..).mp h
  simp only [records,Bool.and_eq_true,Origin.concord_iff,matchesReceipt,beq_iff_eq] at v
  exact ⟨v.1.1.1.1.1.1.2,v.2.1.2,v.2.2,s,z,c,eq⟩

theorem noReplacement {b f t} (h : read b f t=some true) (xs : List Bond) :
    b ∉ ledger xs (episode f) t ∧
    (∀ d ∈ ledger xs (episode f) t, d ∈ xs) ∧
    ∀ d, d.key≠b.key → (d ∈ ledger xs (episode f) t ↔ d ∈ xs) := by
  obtain ⟨v,m,g⟩ := (exact ..).mp h
  have e : End b (episode f) t := by
    simp only [records,Bool.and_eq_true,beq_iff_eq] at v
    exact ⟨m,Or.inr ⟨v.1.1.2,g⟩⟩
  refine ⟨by simp [remaining,e],no_new _ _ _,?_⟩
  intro d a
  exact other _ _ _ _ (fun k => a (k.symm.trans m.2.1))

theorem custom (b f t x) : read b {f with domestic:=x} t=read b f t := rfl

end Dogma.Substitute.Receipt
