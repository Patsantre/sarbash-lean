import Dogma.ThirdFormation
import Dogma.SuretyContract


set_option autoImplicit false
namespace Dogma.Third.Mention

structure File where
  primary : Item Extension
  signers : List Origin.Consent
  agreedText : List (Item Extension)
  papers : List (Item Security)
  archive : List (Item Security)
  cut : Moment

def first (f : File) : Formation.Dossier :=
  let e := f.primary
  let x := e.what
  ⟨⟨e.deal,x.originalDebtor,x.creditor,1,.other x.named⟩,e.uid,f.signers,
    [⟨e.uid,none,.create (promise e)⟩]⟩

def accepted (f : File) :=
  let e := f.primary
  e.time.through f.cut && wellNamed e &&
    (f.agreedText.filter fun w => w.uid==e.uid)==[e] &&
    Formation.issued (first f) (promise e) && Many.distinct (f.signers.map Origin.Consent.actor) &&
    f.signers.all (fun v => decide (v.actor ∈ (Formation.signers (first f)).people))

def later (f : File) := f.papers.filter fun w => w.time.through f.cut
def known (xs : List (Item Security)) (w : Item Security) :=
  let a := w.what.agreement
  (xs.filter fun v => v.deal==w.deal && v.what.agreement.draft==a.draft)==[w] &&
    a.rest.isEmpty && Many.distinct (a.votes.map Origin.Consent.actor) &&
    a.votes.all (fun s => decide (s.actor ∈ a.people))

def inspect (f : File) : Option (Bond × List Bond) := do
  if accepted f && (later f).all (known f.archive) then
    let bs ← signedOnce f.primary (later f) f.cut
    return (promise f.primary,bs)
  else none

theorem record_iff (f a bs) :
    inspect f=some (a,bs) ↔ accepted f=true ∧
      (∀ g ∈ later f, known f.archive g=true) ∧ a=promise f.primary ∧
      signedOnce f.primary (later f) f.cut=some bs := by
  rw [←List.all_eq_true]
  cases h : accepted f <;> cases m : (later f).all (known f.archive) <;>
    cases k : signedOnce f.primary (later f) f.cut <;>
      simp [inspect,h,m,k,bind,Option.bind,pure,and_comm,eq_comm]

theorem debtor {f a bs} (h : inspect f=some (a,bs)) :
    a.debtor=f.primary.what.originalDebtor ∧ a.creditor=f.primary.what.creditor ∧
    a.object=.other f.primary.what.named ∧ a.debtor≠f.primary.what.named ∧
    Origin.Agreed (Formation.signers (first f)) ∧
    f.primary.what.named ∉ (Formation.signers (first f)).people := by
  obtain ⟨t,_,rfl,_⟩ := (record_iff ..).mp h
  simp only [accepted,Bool.and_eq_true,wellNamed,bne_iff_ne] at t
  obtain ⟨⟨⟨⟨⟨_,⟨⟨⟨⟨n,k⟩,_⟩,_⟩,_⟩⟩,_⟩,ok⟩,_⟩,_⟩ := t
  exact ⟨rfl,rfl,rfl,n,((Formation.issued_iff ..).mp ok).2.2.2.2.1,
    by simp [Origin.Assembly.people,Formation.signers,first,Ne.symm n,Ne.symm k]⟩

theorem other_deal (f b) :
    (∃ a bs, inspect f=some (a,bs) ∧ b ∈ bs) ↔
    accepted f=true ∧ (∀ g ∈ later f, known f.archive g=true) ∧
    Many.Distinct ((later f).map Item.deal) ∧ Trace.Admissible (later f) ∧
    ∃ g ∈ later f, g.time.through f.cut=true ∧ Undertook f.primary g b := by
  rw [←signed_iff]
  constructor
  · rintro ⟨a,bs,h,m⟩
    obtain ⟨t,w,_,j⟩ := (record_iff ..).mp h
    exact ⟨t,w,bs,j,m⟩
  rintro ⟨t,w,bs,j,m⟩
  exact ⟨_,bs,(record_iff ..).mpr ⟨t,w,rfl,j⟩,m⟩

theorem signed {f a bs b} (h : inspect f=some (a,bs)) (inBook : b ∈ bs) :
    a.debtor≠b.debtor ∧ a.deal≠b.deal ∧ a.creditor=b.creditor ∧
    b.debtor=f.primary.what.named ∧ ∃ g ∈ f.papers, g.time.through f.cut=true ∧
      f.primary.time.earlier g.time=true ∧ b.source=g.uid ∧
      Origin.Agreed g.what.agreement ∧
      ∃ v ∈ g.what.agreement.votes, v.actor=b.debtor ∧ v.version=g.what.agreement.draft := by
  obtain ⟨_,_,_,_,g,k,t,_,n,_,time,_,_,_,u,_,agree,_,rfl⟩ :=
    (other_deal ..).mp ⟨a,bs,h,inBook⟩
  obtain ⟨_,_,_,p,_,_⟩ := debtor h
  have av := ((record_iff ..).mp h).2.2.1
  exact ⟨p,by rw [av];exact Ne.symm n,by rw [av];rfl,rfl,g,(List.mem_filter.mp k).1,
    t,time,rfl,agree,agree.2 _ u⟩

theorem outsider {d b p} (h : Formation.issued d b=true)
    (n : stranger d.terms p=true) : b.debtor≠p := by
  have own := ((Formation.issued_iff ..).mp h).2.2.2.2.2.1
  simp [stranger] at n
  rintro rfl
  exact own.elim n.1 n.2
end Dogma.Third.Mention
