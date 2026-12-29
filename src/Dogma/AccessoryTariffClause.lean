import Dogma.AccessoryTariff
import Dogma.DelayBenefitSale




set_option autoImplicit false

namespace Dogma.Personal.Transfer.AccessoryTariff
open HistoryBenefits
open HistoryBenefits.Delay (Earlier)
open Routes.Tape (Balance)

abbrev Tariff := Nat → Nat
abbrev Table := List (Nat × Nat)

def schedule (t : Tariff) (m : Nat) : Table :=
  (throughZero m).map fun n => (n,t n)



def verify (t : Tariff) (m : Nat) (a : Table) : Bool :=
  a.all (fun r => decide (r.1≤m) && r.2==t r.1) &&
    (throughZero m).all (fun n => decide ((n,t n) ∈ a))

def Graph (t : Tariff) (m : Nat) (a : Table) : Prop :=
  ∀ n b, (n,b) ∈ a ↔ n≤m ∧ b=t n

theorem verify_iff (t m a) : verify t m a=true ↔ Graph t m a := by
  simp [verify,List.all_eq_true,throughZero_iff]
  constructor
  · rintro ⟨sound,complete⟩ n b
    exact ⟨fun h => sound (n,b) h,fun ⟨u,e⟩ => e.symm ▸ complete n u⟩
  · intro g
    exact ⟨fun r h => (g r.1 r.2).mp h,fun n h => (g n (t n)).mpr ⟨h,rfl⟩⟩

theorem arbitrary (t m) : verify t m (schedule t m)=true := by
  rw [verify_iff]
  intro n b
  simp [schedule,List.mem_map,throughZero_iff,eq_comm (a:=b)]
  constructor
  · rintro ⟨a,u,rfl,e⟩; exact ⟨u,e⟩
  · rintro ⟨u,e⟩; exact ⟨n,u,rfl,e⟩

theorem fixed {t u m a} (p : verify t m a=true) (q : verify u m a=true)
    {n : Nat} (k : n≤m) : t n=u n :=
  (((verify_iff ..).mp q n (t n)).mp (((verify_iff ..).mp p n (t n)).mpr ⟨k,rfl⟩)).2

inductive Division where
  | proportional | indivisible | unsettled
  deriving DecidableEq, Repr

structure Clause where
  id : Key
  debt : Bond
  words : String
  rows : Table
  cap : Nat
  division : Division
  deriving DecidableEq, Repr



structure Plea where
  defect : Alert.Defect
  debt : Bond
  clause : Key
  reason : String
  merits : Evidence
  deriving DecidableEq, Repr

structure Bundle where
  term : Clause
  pleas : List Plea
  deriving DecidableEq, Repr



structure Dossier where
  old : Bundle
  copy : Clause
  debtor : Forfeit.Writing.Assent
  creditor : Forfeit.Writing.Assent
  signed : Moment
  operative : Evidence
  callId : Key

structure File extends Dossier where
  incident : Redress.Fault.File



def quiet (h : Wire) (d : Dossier) : Alert.File :=
  let n := Promise.amount (Promise.prepare h.cover h.debt h.demand) h.debt.due
  ⟨⟨⟨{h.debt.principal with units:=h.debt.due},h.cover.guaranty.surety,n,
    h.cover.signed,.security false,true⟩,d.callId,h.demand,n,none⟩,
    h.receipt.time,[],[],d.old.pleas.map Plea.defect,[],[],[],false⟩

theorem noNotice (h d) : Alert.Omission.Absent (quiet h d) := by
  simp [Alert.Omission.Absent,quiet,Alert.atPayment]

def OldPlea (h : Wire) (d : Dossier) (p : Plea) : Prop :=
  p.debt=h.debt.principal ∧ p.clause=d.old.term.id ∧ p.reason≠"" ∧
  d.signed.through p.defect.available=true ∧ p.defect.available.earlier h.receipt.time=true

instance (h d p) : Decidable (OldPlea h d p) := by unfold OldPlea; infer_instance

def PapersMatch (h : Wire) (d : Dossier) : Prop :=
  d.old.term.debt=h.debt.principal ∧ d.copy=d.old.term ∧ d.old.term.words≠"" ∧
  d.signed=h.debt.file.born ∧ d.signed.earlier h.receipt.time=true ∧
  d.debtor=⟨h.debt.principal.debtor,true⟩ ∧ d.creditor=⟨h.debt.principal.creditor,true⟩

instance (h d) : Decidable (PapersMatch h d) := by unfold PapersMatch; infer_instance

def ids (h : Wire) (xs : Earlier) (d : Dossier) :=
  d.callId :: h.receipt.uid :: xs.map Item.uid

def issueIds (d : Dossier) := d.old.pleas.map (fun p => p.defect.id)

def sourceOK (t : Tariff) (h : Wire) (xs : Earlier) (d : Dossier) (w : Balance) (z : Result) :=
  let b := book h w
  decide (PapersMatch h d) && verify t h.debt.principal.units d.old.term.rows &&
  EventKeys.distinct (ids h xs d) && EventKeys.distinct (issueIds d) &&
  d.old.pleas.all (fun p => decide (OldPlea h d p)) &&
  Alert.distinctFile (quiet h d) b.payment &&
  Alert.matchesDebt (Alert.atPayment (quiet h d)) b.payment z z.successor

def Source (t : Tariff) (h : Wire) (xs : Earlier) (d : Dossier) (w : Balance) (z : Result) : Prop :=
  PapersMatch h d ∧ Graph t h.debt.principal.units d.old.term.rows ∧
  EventKeys.Unique (ids h xs d) ∧ EventKeys.Unique (issueIds d) ∧
  (∀ p ∈ d.old.pleas, OldPlea h d p) ∧
  Alert.distinctFile (quiet h d) (book h w).payment=true ∧
  Alert.matchesDebt (Alert.atPayment (quiet h d)) (book h w).payment z z.successor=true

theorem source_iff (t h xs d w z) : sourceOK t h xs d w z=true ↔ Source t h xs d w z := by
  simp only [sourceOK,Source,Bool.and_eq_true,decide_eq_true_eq,verify_iff,
    EventKeys.distinct_iff,List.all_eq_true,and_assoc]

theorem Source.oppose {t h xs d w z} (a : Source t h xs d w z) (g : Payment h xs w z)
    {p : Plea} (mem : p ∈ d.old.pleas) (v b r) :
    let c := book h w
    p.defect ∈ (quiet h d).issues ∧
    Alert.oppose v b r (quiet h d) p.defect c.payment c.claim c.paid c.reading c.clauses
      z.successor h.cut=some false := by
  obtain ⟨_,_,_,_,_,df,same⟩ := a
  obtain ⟨bound,ret,_⟩ := g.2.2.2
  exact ⟨List.mem_map.mpr ⟨p,mem,rfl⟩,
    (Alert.Omission.preserve _ _ _ _ _ _ _ _ _ _ _ _ _ (noNotice h d)).mpr
      ⟨df,bound,ret,⟨z,g.titleOfPayment,same⟩,rfl⟩⟩




structure Transmission where
  balance : Balance
  right : Result
  cause : Cession.Basis
  original : Bundle
  operative : Evidence

def carry (t : Tariff) (h : Wire) (xs : Earlier) (d : Dossier) : Option Transmission := do
  let (w,z) ← principal h xs
  if sourceOK t h xs d w z then
    some ⟨w,z,(entry (book h w).payment).cause,d.old,d.operative⟩
  else none

theorem carry_iff (t h xs d a) : carry t h xs d=some a ↔
    Facts h xs ∧ Source t h xs d (settlement h) (content h) ∧
    a.balance=settlement h ∧ a.right=content h ∧
    a.cause=.expense (.surety h.debt.principal h.cover.guaranty.surety)
      (book h (settlement h)).payment.paid ∧
    a.original=d.old ∧ a.operative=d.operative := by
  constructor
  · intro ok
    obtain ⟨⟨w,z⟩,u,k⟩ := Option.bind_eq_some.mp ok
    obtain ⟨f,rfl,rfl⟩ := (payment_iff ..).mp ((principal_iff ..).mp u)
    dsimp only at k
    split at k
    · next q =>
      cases k
      exact ⟨f,(source_iff ..).mp q,rfl,rfl,rfl,rfl,rfl⟩
    · contradiction
  · cases a
    rintro ⟨f,src,hw,hz,hc,ho,hv⟩
    dsimp only at hw hz hc ho hv
    subst_vars
    have k := (principal_iff h xs (settlement h) (content h)).mpr
      ((payment_iff ..).mpr ⟨f,rfl,rfl⟩)
    simp [carry,k,(source_iff ..).mpr src]
    rfl

def admissible (t : Tariff) (h : Wire) (xs : Earlier) (d : File) (w : Balance) (z : Result) :=
  let b := book h w
  sourceOK t h xs d.toDossier w z &&
  decide (d.incident.breach.debt=h.debt.principal) &&
  decide (Later z (Delay.restate b d.incident) b)

def Linked (t : Tariff) (h : Wire) (xs : Earlier) (d : File) (w : Balance) (z : Result) : Prop :=
  Source t h xs d.toDossier w z ∧
  d.incident.breach.debt=h.debt.principal ∧ d.incident.breach.kind=.missing ∧
  z.terms.due.earlier d.incident.breach.event=true ∧
  z.date.earlier d.incident.breach.event=true ∧ d.incident.breach.event.through h.cut=true

theorem admissible_iff (t h xs d w z) : admissible t h xs d w z=true ↔ Linked t h xs d w z := by
  simp only [admissible,Linked,Bool.and_eq_true,decide_eq_true_eq,source_iff,
    Later,Delay.restate,and_assoc,true_and]
  rfl

end Dogma.Personal.Transfer.AccessoryTariff
