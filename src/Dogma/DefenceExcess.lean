import Dogma.DefencePartDecision



set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment.Fraction.Over
open Arrangement Arrangement.Source Portion
open Transfer.SuretyOutcome (Cover Joint)

def proper (c : Cover) (a : Joint) (h : History) (r : Item Bond) (d : Defect)
    (p : Dossier) (b : Bond) :=
  p.ref == reference c h.raw && p.issue == d && p.whole == .yes && p.complete == .yes &&
  {b with units:=r.what.units} == r.what && decide (0 < r.what.units) &&
  Trace.ordered (seen p r) &&
  ((seen p r).all fun e => b.direct e && a.actual.time.earlier e.time &&
    e.time.earlier r.time && e.uid != r.uid &&
    decide (e.uid ∉ a.actual.uid :: (serials h.raw ++ a.previous.map Item.uid)))

def ExactFile (c : Cover) (a : Joint) (h : History) (r : Item Bond) (d : Defect)
    (p : Dossier) (b : Bond) :=
  p.ref = reference c h.raw ∧ p.issue = d ∧ p.whole = .yes ∧ p.complete = .yes ∧
  {b with units:=r.what.units} = r.what ∧ 0 < r.what.units ∧
  Trace.Admissible (seen p r) ∧
  (∀ e ∈ seen p r, Qualifies b e ∧ a.actual.time.earlier e.time = true ∧
    e.time.earlier r.time = true ∧ e.uid ≠ r.uid ∧
    e.uid ∉ a.actual.uid :: (serials h.raw ++ a.previous.map Item.uid))

theorem proper_iff (c a h r d p b) :
    proper c a h r d p b = true ↔ ExactFile c a h r d p b := by
  simp only [proper,ExactFile,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Trace.ordered_iff,
    List.all_eq_true,direct_iff,decide_eq_true_eq,and_assoc]

def RegisteredClaim (c : Cover) (a : Joint) (h : History) (x : Filing) (r : Item Bond)
    (d : Defect) (p : Dossier) (b : Bond) :=
  Registered c h ∧ Presented c h.raw x ∧ Later c a h.raw r ∧ d ∈ h.raw.issues ∧
  Title c a h b ∧ ExactFile c a h r d p b



def inspect (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) (p : Dossier) : Option (Bond × Bool) := do
  if registered c h = true ∧ x = filing c h.raw ∧ Later c a h.raw r ∧ d ∈ h.raw.issues then
    let y ← Portion.review c a (before c h) w v
    if proper c a h r d p y.title.successor then some (y.title.successor,decide (d ∈ y.lost))
    else none
  else none

theorem inspect_iff (c a h x w v r d p b k) :
    inspect c a h x w v r d p = some (b,k) ↔
    RegisteredClaim c a h x r d p b ∧ (k = true ↔ Forfeit c h w v d) := by
  constructor
  · unfold inspect
    split
    · next t =>
      simp only [bind,Option.bind_eq_some]
      rintro ⟨y,u,g⟩
      split at g
      · next j =>
        cases g
        have reg := (registered_iff ..).mp t.1
        refine ⟨⟨reg,(filing_iff ..).mp t.2.1,t.2.2.1,t.2.2.2,
          (AfterPayment.title_iff reg a w v _).mp ⟨y,u,rfl⟩,(proper_iff ..).mp j⟩,?_⟩
        rw [decide_eq_true_eq,(Portion.lists u d).1,held_iff]
        rfl
      · contradiction
    · simp
  · rintro ⟨⟨reg,f,l,i,t,bound⟩,loss⟩
    obtain ⟨y,u,rfl⟩ := (AfterPayment.title_iff reg a w v _).mpr t
    have g : decide (d ∈ y.lost) = k := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,loss,(Portion.lists u d).1,held_iff]
      rfl
    simp [inspect,(registered_iff ..).mpr reg,(filing_iff ..).mpr f,l,i,u,
      (proper_iff ..).mpr bound,g]


theorem admitted_iff (c a h x r d p b) :
    Admitted c a h x r d p b ↔
      RegisteredClaim c a h x r d p b ∧ paid p r b + r.what.units ≤ b.units := by
  simp only [Admitted,RegisteredClaim,WithinTitle,ExactFile,←received_iff,
    exists_eq_left',paid,and_assoc]

theorem amount {c a h x r d p b} (g : RegisteredClaim c a h x r d p b) :
    b.units = OriginalReceipt.booked c a ∧ 0 < r.what.units := by
  obtain ⟨_,_,_,_,t,_,_,_,_,_,u,_⟩ := g
  obtain ⟨z,v,w⟩ := (OriginalReceipt.grounded_iff ..).mpr t.2.1
  exact ⟨w.symm.trans (OriginalReceipt.amounts v).2.2.2.2.1,u⟩

structure Answer where
  title : Bond
  cash : Account
  demand : Account
  plea : Option Outcome
  deriving Repr, DecidableEq

def fill (p : Dossier) (r : Item Bond) (b : Bond) (z : Outcome) : Answer :=
  let cash := balance b r.time (seen p r)
  let q := settle cash.openAmount r.what.units
  ⟨b,cash,q,if 0 < q.credited then some z else none⟩

def read (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) (p : Dossier) (cut : Cut) :=
  (inspect c a h x w v r d p).map fun y => fill p r y.1 (resolve h d r.time cut y.2)

def Answered (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) (p : Dossier) (cut : Cut) (u : Answer) :=
  RegisteredClaim c a h x r d p u.title ∧
  (∃ n, Received u.title r.time (seen p r) n ∧ Balances u.title.units n u.cash) ∧
  Balances u.cash.openAmount r.what.units u.demand ∧
  ∃ z, Meaning c h w v r d cut z ∧
    (if 0 < u.demand.credited then some z else none) = u.plea

theorem answer_iff (c a h x w v r d p cut u) :
    read c a h x w v r d p cut = some u ↔ Answered c a h x w v r d p cut u := by
  rw [read,Option.map_eq_some']
  constructor
  · rintro ⟨⟨b,k⟩,y,rfl⟩
    obtain ⟨g,loss⟩ := (inspect_iff ..).mp y
    exact ⟨g,(Dogma.balance_iff ..).mp rfl,(Dogma.settle_iff ..).mp rfl,_,
      (resolve_iff loss _).mp rfl,rfl⟩
  rintro ⟨g,q,e,z,m,t⟩
  have i : ∃ k : Bool, k = true ↔ Forfeit c h w v d := by
    by_cases u : Forfeit c h w v d
    · exact ⟨true,iff_of_true rfl u⟩
    · exact ⟨false,iff_of_false Bool.false_ne_true u⟩
  obtain ⟨k,i⟩ := i
  refine ⟨(u.title,k),(inspect_iff ..).mpr ⟨g,i⟩,?_⟩
  have r1 := (Dogma.balance_iff ..).mpr q
  have r2 := (Dogma.settle_iff ..).mpr e
  simp only [fill,r1,r2,(resolve_iff i z).mpr m,t]

end Dogma.Personal.Alert.AfterPayment.Fraction.Over
