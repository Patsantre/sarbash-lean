import Dogma.ContinuationThing


set_option autoImplicit false
namespace Dogma.ContinuationThing
open Personal Personal.Promise Personal.Transfer.Inheritance.File
open Personal.Transfer.Collateral.Damage
open Current
open Obligations.Surety (Heir)
open Obligations.Surety.Change (Succession)

variable {h : History} {z : Result} {p : Party}

theorem Facts.ready (f : Facts h p) : Ready h.i p h.cut := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_⟩ := f
  exact r

theorem Facts.journal (f : Facts h p) : Ledger.Accurate h.i p (h.title p) h.cut h.xs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,j⟩ := f
  exact j

theorem Facts.shape (f : Facts h p) : Shape h := f.2.2.2.1

theorem Facts.support (f : Facts h p) : Supports h := f.2.2.2.2.2.2.1



theorem event_iff {n q : Nat} (f : Facts h p) (b : Balance h p n q) (pos : 0 < q) :
    preserved h = some ⟨h.original,p,h.deed.id,h.deed.surety,h.form.kind,n,q⟩ ↔
      Authority h p := by
  rw [preserved_iff]
  exact ⟨fun a => a.1.1,fun a => ⟨⟨a,f,rfl,rfl,rfl,rfl,b⟩,pos⟩⟩




theorem extent_iff (f : Facts h p) (q : Nat) :
    (∃ z, preserved h = some z ∧ z.party = p ∧ z.left = q) ↔
      Authority h p ∧ 0 < q ∧ h.first + h.last p + q = h.original.units := by
  constructor
  · rintro ⟨z,e,rfl,rfl⟩
    obtain ⟨⟨a,_,_,_,_,_,b⟩,pos⟩ := (preserved_iff ..).mp e
    obtain ⟨_,x,y⟩ := (balance_iff ..).mp b
    exact ⟨a,pos,by omega⟩
  · rintro ⟨a,pos,eq⟩
    have b : Balance h p (h.last p + q) q := (balance_iff ..).mpr ⟨by omega,by omega,rfl⟩
    exact ⟨_,(event_iff f b pos).mpr a,rfl,rfl⟩

theorem death_iff {e : Data} {n q : Nat} (ev : h.event = .death e)
    (f : Facts h (heir e)) (b : Balance h (heir e) n q) (pos : 0 < q) :
    preserved h = some ⟨h.original,heir e,h.deed.id,h.deed.surety,h.form.kind,n,q⟩ ↔
    e.paid = [] ∧ h.original.debtor = e.death.who ∧
    e.nature.debtor.personal = false ∧ e.nature.debtor.otherwise = false ∧
    Mortal.Accepted e.death e.accepted h.cut e.known := by
  rw [event_iff f b pos,Authority,ev]
  constructor
  · rintro ⟨paid,⟨_,_,who,_,a,d,acc,_⟩,_⟩
    exact ⟨paid,who,a,d,acc⟩
  · rintro ⟨paid,who,a,d,acc⟩
    obtain ⟨_,⟨valid,deb,cred,_⟩,_,time⟩ := f.ready
    obtain ⟨ord,_,pre,_⟩ := f.journal
    obtain ⟨_,_,_,_,start,stop,_⟩ := time
    have cut : e.death.happened.through h.cut = true := by
      change e.death.happened.through e.accepted.date = true at start
      change e.accepted.date.through h.cut = true at stop
      simp only [Moment.through_iff] at start stop ⊢
      omega
    refine ⟨paid,⟨rfl,⟨?_,Ledger.beginning _ _ ord,?_⟩,who,cut,a,d,acc,?_⟩,rfl⟩
    · exact fun eq => valid.2.2.1 (cred.symm.trans (eq.symm.trans deb))
    · intro x m
      obtain ⟨ok,_,lt⟩ := pre x m
      change x.time.earlier e.death.happened = true at lt
      refine ⟨ok,?_,fun _ => lt⟩
      rw [Moment.before_iff] at lt
      rw [Moment.through_iff] at cut ⊢
      omega
    · obtain ⟨jump,full,_⟩ := (balance_iff ..).mp b
      change 0 < h.original.units - h.first
      omega

theorem company_iff {x : Company.Record} {n q : Nat} (ev : h.event = .company x)
    (f : Facts h p) (b : Balance h p n q) (pos : 0 < q) :
    preserved h = some ⟨h.original,p,h.deed.id,h.deed.surety,h.form.kind,n,q⟩ ↔
    Company.One h.i x h.cut p.now ∧ x.ordinary = true ∧
    (x.form = .conversion → p.now = h.original.debtor) ∧
    p.event = x.occurred ∧ p.since = x.occurred := by
  rw [event_iff f b pos,Authority,ev]
  constructor
  · rintro ⟨u,a,o,d,rfl⟩
    exact ⟨a,o,d,rfl,rfl⟩
  · rintro ⟨a,o,d,m,k⟩
    exact ⟨p.now,a,o,d,by cases p; simp_all [Company.atChange]⟩

theorem other {x} (ev : h.event = .other x) : review h = none := by
  rw [refused_iff]
  simp [Authority,ev]

theorem conserved (ok : review h = some z) :
    z.original = h.subject ∧ z.original.debtor = h.deed.debtor ∧
    z.current = {h.subject with debtor := z.party.now, units := z.left} ∧
    z.instrument = h.deed.id ∧ z.surety = h.deed.surety ∧ z.kind = h.form.kind ∧
    0 < z.upon ∧ h.first + z.upon = h.subject.units ∧
    h.last z.party + z.left = z.upon ∧
    (z.left = 0 ↔ h.first + h.last z.party = h.subject.units) := by
  obtain ⟨_,f,orig,id,s,k,b⟩ := (review_iff ..).mp ok
  obtain ⟨n,a,d⟩ := (balance_iff ..).mp b
  have addr : h.original.debtor = h.deed.debtor := f.ready.2.1.2.1
  rw [f.1]
  exact ⟨orig,by rw [orig,addr],by rw [Result.current,orig],id,s,k,n,a,d,by omega⟩

theorem individual (ok : preserved h = some z) (one : h.measure = .individual) :
    z.upon = 1 ∧ z.left = 1 ∧ h.first = 0 ∧ h.last z.party = 0 := by
  obtain ⟨⟨_,f,_,_,_,_,b⟩,pos⟩ := (preserved_iff ..).mp ok
  have unit := f.shape.2 one
  obtain ⟨_,_,_⟩ := (balance_iff ..).mp b
  omega



theorem noRetroactive (ok : review h = some z) :
    (∀ x ∈ h.xs.prior, x.what.giver = h.deed.debtor ∧ x.time.earlier z.party.event = true) ∧
    (∀ x ∈ h.xs.later, x.what.giver = z.party.now ∧ z.party.since.through x.time = true) ∧
    (z.party.now ≠ h.deed.debtor →
      Denial.linked (recipient h.i z.party) ≠ .ok ()) := by
  have f := ((review_iff ..).mp ok).2.1
  obtain ⟨_,_,a,b⟩ := f.journal
  refine ⟨?_,?_,?_⟩
  · intro x m
    obtain ⟨⟨_,_,who,_⟩,_,t⟩ := a x m
    exact ⟨who.1.symm.trans f.ready.2.1.2.1,t⟩
  · intro x m
    obtain ⟨⟨_,_,who,_⟩,d,_⟩ := b x m
    exact ⟨who.1.symm,d⟩
  · intro ne bad
    exact ne ((Denial.linked_iff ..).mp bad).2.1


theorem changedRecord (bad : h.subject ≠ h.original) : review h = none := by
  rw [refused_iff]
  exact fun ⟨_,_,_,_,f,_⟩ => bad f.1


theorem oldGap (i : Input) (k : Key) (thing : i.file.payment.primary.b.object = .thing k)
    (e x v s t) :
    inheritance i e v s t = none ∧ Company.examine i x v s t = none := by
  constructor
  · cases a : inheritance i e v s t with
    | none => rfl
    | some w =>
      have money := ((heritage ..).mp a).1.2.2.2.1
      rw [thing] at money
      contradiction
  · cases a : Company.examine i x v s t with
    | none => rfl
    | some w =>
      have money := ((Company.company_iff ..).mp a).1.2.2.1
      rw [thing] at money
      contradiction



theorem oldLedger (ok : review h = some z) (route v s) :
    Ledger.see h.i route v s h.cut h.xs = none := by
  obtain ⟨k,thing⟩ := ((review_iff ..).mp ok).2.1.shape.1
  change h.i.file.payment.primary.b.object = .thing k at thing
  cases a : Ledger.see h.i route v s h.cut h.xs with
  | none => rfl
  | some w =>
    obtain ⟨u,stage,_⟩ := (Ledger.seen ..).mp a
    cases route with
    | death e =>
      have money := ((heritage ..).mp stage).1.2.2.2.1
      rw [thing] at money
      contradiction
    | company x =>
      have money := ((Company.company_iff ..).mp stage).1.2.2.1
      rw [thing] at money
      contradiction
    | initial =>
      have no : ¬ Ledger.plain h.i h.cut := by
        intro g
        have money := g.2.1
        rw [thing] at money
        contradiction
      simp [Ledger.stage,no] at stage



theorem base (d n t old : Nat) (e : Heir Nat) (survives : Bool) :
    ((Succession.reorganization d n).atDay old t).standing = .continues ∧
    (((Succession.death d e survives).atDay old t).standing = .continues ↔
      t < d ∨ survives = true) ∧
    (t < d → ((Succession.reorganization d n).atDay old t).debtor = old ∧
      ((Succession.death d e survives).atDay old t).debtor = old) := by
  cases survives <;> by_cases lt : t < d <;> simp [Succession.atDay,lt]

def recordedHeir (e : Data) : Heir Nat :=
  ⟨e.accepted.heir,e.accepted.value,e.accepted.consumed⟩



theorem deathBase {e : Data} (ok : review h = some z) (ev : h.event = .death e) :
    let u := (Succession.death e.death.happened.day (recordedHeir e)
      (Mortal.permits e.nature .debtor .general)).atDay h.original.debtor h.cut.day
    u.standing = .continues ∧ u.debtor = z.party.now ∧
    h.original.debtor = e.death.who ∧ z.party.now ≠ h.original.debtor ∧
    Mortal.acquire (Ledger.estate h.i e h.xs) e.accepted h.cut e.known true =
      some {h.original with debtor := z.party.now,units := z.upon} := by
  obtain ⟨a,_,_,_,_,_,b⟩ := (review_iff ..).mp ok
  rw [Authority,ev] at a
  obtain ⟨_,basis,w⟩ := a
  have ⟨_,_,who,cut,m,l,accepted,_⟩ := basis
  change h.original.debtor = e.death.who at who
  change e.death.happened.through h.cut = true at cut
  change e.nature.debtor.personal = false at m
  change e.nature.debtor.otherwise = false at l
  have day : ¬ h.cut.day < e.death.happened.day := by rw [Moment.through_iff] at cut; omega
  have perm : Mortal.permits e.nature .debtor .general = true := by
    simp [Mortal.permits,Mortal.strict,Mortal.nature,m,l]
  obtain ⟨_,eq,_⟩ := (balance_iff ..).mp b
  have units : z.upon = Principal.unpaid (Ledger.estate h.i e h.xs) h.cut := by
    change z.upon = h.original.units - h.first
    omega
  rw [w]
  refine ⟨by simp [Succession.atDay,day,perm],by simp [Succession.atDay,day,heir,recordedHeir],
    who,?_,?_⟩
  · rw [who]
    exact accepted.2.2.1
  · rw [units]
    exact ((Principal.inherited_iff ..).mpr ⟨basis,rfl⟩).2

theorem companyBase {x : Company.Record} (ok : review h = some z) (ev : h.event = .company x) :
    let u := (Succession.reorganization x.occurred.day z.party.now).atDay
      h.original.debtor h.cut.day
    u.standing = .continues ∧ u.debtor = z.party.now ∧
    Company.One h.i x h.cut z.party.now ∧
    (x.form = .conversion → z.party.now = h.original.debtor) := by
  obtain ⟨a,f,_⟩ := (review_iff ..).mp ok
  rw [Authority,ev] at a
  obtain ⟨q,o,_,c,w⟩ := a
  have cut := f.ready.2.2.2.2.2.2.2.2.1
  rw [w] at cut ⊢
  change x.occurred.through h.cut = true at cut
  have day : ¬ h.cut.day < x.occurred.day := by rw [Moment.through_iff] at cut; omega
  exact ⟨rfl,by simp [Succession.atDay,day],o,c⟩

end Dogma.ContinuationThing
