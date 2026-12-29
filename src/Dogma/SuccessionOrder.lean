import Dogma.ContinuationThingClaim




set_option autoImplicit false
namespace Dogma.SuccessionOrder
open Personal Personal.Promise Personal.Transfer.Inheritance.File
open Personal.Transfer.Collateral.Damage Current ContinuationThing
open Obligations.Surety (Route)

abbrev Account := ContinuationThing.Result



def recorded (h : History) (p : Party) : Bool :=
  h.subject == h.original &&
  h.i.data.catalogue.filter (fun b => b.key == h.original.key) == [h.original] &&
  h.deed.id != h.original.key && shape h && contract h.deed.formation && backs h &&
  h.i.offer.isNone && h.i.facts.starts.earlier p.event &&
  h.cut.earlier h.i.file.payment.move.date && allowed h.i p h.cut &&
  Denial.dated h.i &&
  h.i.data.defaultAt.all (h.i.file.payment.primary.terms.due.through ·) &&
  Ledger.valid h.i p (h.title p) h.cut h.xs

def Record (h : History) (p : Party) : Prop :=
  h.subject = h.original ∧
  h.i.data.catalogue.filter (fun b => b.key == h.original.key) = [h.original] ∧
  h.deed.id ≠ h.original.key ∧ Shape h ∧ contract h.deed.formation = true ∧
  Supports h ∧ h.i.offer = none ∧ h.i.facts.starts.earlier p.event = true ∧
  h.cut.earlier h.i.file.payment.move.date = true ∧ Ready h.i p h.cut ∧
  Denial.Chronology h.i ∧
  (∀ d, h.i.data.defaultAt = some d → h.i.file.payment.primary.terms.due.through d = true) ∧
  Ledger.Accurate h.i p (h.title p) h.cut h.xs

theorem recorded_iff (h p) : recorded h p = true ↔ Record h p := by
  have d : h.i.data.defaultAt.all (h.i.file.payment.primary.terms.due.through ·) = true ↔
      ∀ u, h.i.data.defaultAt = some u → h.i.file.payment.primary.terms.due.through u = true := by
    cases h.i.data.defaultAt <;> simp [Option.all]
  have o : h.i.offer.isNone = true ↔ h.i.offer = none := by cases h.i.offer <;> simp
  simp only [recorded,Record,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,shape_iff,backs_iff,
    d,o,allowed_iff,Denial.dated_iff,Ledger.valid_iff,and_assoc]

def inspect (h : History) : Option Account := do
  let p ← locate h
  if recorded h p && decide (h.first < h.original.units ∧ h.first + h.last p ≤ h.original.units)
  then some (total h p) else none

def Transmitted (h : History) (z : Account) :=
  Authority h z.party ∧ Record h z.party ∧
  z.original = h.original ∧ z.instrument = h.deed.id ∧ z.surety = h.deed.surety ∧
  z.kind = h.form.kind ∧ Balance h z.party z.upon z.left


def withRoute (h : History) (r : Route) : History :=
  let f := h.i.file.payment
  {h with i := {h.i with file := {h.i.file with payment := {f with i := {f.i with route := r}}}}}

theorem oldCheck (h p) : check h p = (recorded h p && h.deed.route == .solidary) := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,recorded,Bool.and_eq_true,and_assoc,and_comm,and_left_comm]

theorem recorded_mode (h p r) : recorded (withRoute h r) p = recorded h p := by
  rfl

theorem locate_mode (h r) : locate (withRoute h r) = locate h := by
  cases e : h.event <;> simp only [locate,withRoute,e] <;> rfl

theorem sameBalance (h r) : inspect (withRoute h r) = inspect h := by
  unfold inspect
  rw [locate_mode]
  simp only [recorded_mode]
  rfl

theorem legacy (h : History) (s : h.deed.route = .solidary) :
    inspect h = review h := by
  simp only [inspect,review,oldCheck,s,beq_self_eq_true,Bool.and_true]

theorem legacyGap (h : History) (s : h.deed.route ≠ .solidary) : review h = none := by
  rw [ContinuationThing.refused_iff]
  rintro ⟨p,_,_,_,f,_⟩
  exact s f.2.2.2.2.2.1

private theorem bridge (h z) :
    Permitted (withRoute h .solidary) z ↔ Transmitted h z := by
  simp only [Permitted,Transmitted,←locate_iff,←check_iff,←recorded_iff,locate_mode,
    oldCheck,recorded_mode,show (withRoute h .solidary).deed.route = .solidary from rfl,
    beq_self_eq_true,Bool.and_true]
  rfl

theorem inspect_iff (h z) : inspect h = some z ↔ Transmitted h z := by
  rw [←bridge,←review_iff,←legacy (withRoute h .solidary) rfl,sameBalance]

theorem event_iff {h : History} {p : Party} {n q : Nat} (f : Record h p)
    (b : Balance h p n q) :
    inspect h = some ⟨h.original,p,h.deed.id,h.deed.surety,h.form.kind,n,q⟩ ↔
      Authority h p := by
  rw [inspect_iff]
  exact ⟨And.left,fun a => ⟨a,f,rfl,rfl,rfl,rfl,b⟩⟩

theorem death_iff {h : History} {e : Data} {n q : Nat} (ev : h.event = .death e)
    (f : Record h (heir e)) (b : Balance h (heir e) n q) (pos : 0 < q) :
    inspect h = some ⟨h.original,heir e,h.deed.id,h.deed.surety,h.form.kind,n,q⟩ ↔
    e.paid = [] ∧ h.original.debtor = e.death.who ∧
    e.nature.debtor.personal = false ∧ e.nature.debtor.otherwise = false ∧
    Mortal.Accepted e.death e.accepted h.cut e.known := by
  let g := withRoute h .solidary
  have a : Facts g (heir e) := (check_iff ..).mp (by
    rw [oldCheck,show g.deed.route = .solidary from rfl]
    exact Bool.and_eq_true _ _ |>.mpr ⟨(recorded_iff ..).mpr f,rfl⟩)
  rw [←sameBalance h .solidary,legacy (withRoute h .solidary) rfl]
  have step := ContinuationThing.death_iff (h:=g) ev a b pos
  rw [preserved_iff, ←review_iff] at step
  exact (show review g = some ⟨g.original,heir e,g.deed.id,g.deed.surety,g.form.kind,n,q⟩ ↔
    _ from (and_iff_left pos).symm.trans step)

theorem company_iff {h : History} {p : Party} {x : Company.Record} {n q : Nat}
    (ev : h.event = .company x) (f : Record h p) (b : Balance h p n q) :
    inspect h = some ⟨h.original,p,h.deed.id,h.deed.surety,h.form.kind,n,q⟩ ↔
    Company.One h.i x h.cut p.now ∧ x.ordinary = true ∧
    (x.form = .conversion → p.now = h.original.debtor) ∧
    p.event = x.occurred ∧ p.since = x.occurred := by
  rw [event_iff f b,Authority,ev]
  constructor
  · rintro ⟨_,a,o,c,rfl⟩
    exact ⟨a,o,c,rfl,rfl⟩
  · rintro ⟨a,o,c,u,v⟩
    exact ⟨p.now,a,o,c,by cases p; simp_all [Company.atChange]⟩

theorem conserved {h z} (a : inspect h = some z) :
    z.original = h.subject ∧ z.current = {h.subject with debtor := z.party.now, units := z.left} ∧
    0 < z.upon ∧ h.first + z.upon = h.subject.units ∧ h.last z.party + z.left = z.upon ∧
    (z.left = 0 ↔ h.first + h.last z.party = h.subject.units) ∧
    (∀ x ∈ h.xs.later, x.what.giver = z.party.now ∧ z.party.since.through x.time = true) := by
  obtain ⟨_,f,orig,_,_,_,b⟩ := (inspect_iff ..).mp a
  obtain ⟨n,u,v⟩ := (ContinuationThing.balance_iff ..).mp b
  rw [f.1]
  refine ⟨orig,by rw [ContinuationThing.Result.current,orig],n,u,v,by omega,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,later⟩ := f
  intro x m
  obtain ⟨⟨_,_,giver,_⟩,since,_⟩ := later x m
  exact ⟨giver.1.symm,since⟩


theorem amount_iff {h z} (ok : Transmitted h z) (pos : 0 < z.left) (v a) :
    request h z v = a ↔ Answer h z v a := by
  have k := answer_iff ((bridge h z).mpr ok) pos v a
  have eq : request (withRoute h .solidary) z v = request h z v := by
    cases u : h.form <;> simp only [request,withRoute,u] <;> rfl
  rw [eq] at k
  exact k

end Dogma.SuccessionOrder
