import Dogma.DepositGrounds



set_option autoImplicit false
namespace Dogma.Deposit.Third
open Foreign (Tender)
def same (f : File) (t : Tender) :=
  f.debt==t.frame.principal && f.date==t.frame.proposal.time &&
    f.office.who != t.frame.proposal.what.giver && t.frame.intact && Foreign.inFull t

def right (v : Foreign.Reading) (f : File) (t : Tender) :=
  same f t && Foreign.must v t && f.office.kind==.notary && byLaw f

theorem equivalent (v f t) : right v f t=true ↔
    f.debt=t.frame.principal ∧ f.date=t.frame.proposal.time ∧
    f.office.who≠t.frame.proposal.what.giver ∧ t.frame.intact=true ∧
    t.frame.proposal.what.units=t.frame.principal.units ∧
    Foreign.Proper t ∧ (∃ a, Foreign.Cause v t a) ∧
    f.office.kind=.notary ∧ Statutory f := by
  simp [right,same,Foreign.inFull,Foreign.required_iff,byLaw_iff,and_assoc]

theorem usual (v f t) (a : same f t=true) (b : Foreign.must v t=true)
    (c : f.office.kind=.notary) : right v f t=byLaw f := by
  simp [right,a,b,c]

def destination (f : File) (t : Tender) :=
  {f.towards with debtor:=t.frame.proposal.what.giver}

def receives (f : File) (t : Tender) (d : Contribution) :=
  d.accepted && d.forWhom==f.debt.creditor && d.receipt.time==f.date &&
    d.receipt.uid != t.frame.proposal.uid &&
    (Actor.opened t.frame).all (fun z => z.uid != d.receipt.uid) &&
    (destination f t).direct d.receipt && d.receipt.what.units==f.debt.units

def credit (v f t d) (cut : Moment) :=
  if right v f t && receives f t d && d.receipt.time.through cut then f.debt.units else 0

theorem posted (v f t d cut) : 0<credit v f t d cut ↔
    right v f t=true ∧ d.accepted=true ∧ d.forWhom=f.debt.creditor ∧
    d.receipt.time=f.date ∧ d.receipt.uid≠t.frame.proposal.uid ∧
    (∀ z∈Actor.opened t.frame,z.uid≠d.receipt.uid) ∧
    Qualifies (destination f t) d.receipt ∧ d.receipt.what.units=f.debt.units ∧
    d.receipt.time.through cut=true := by
  have k : right v f t=true → 0<f.debt.units := by
    intro h
    obtain ⟨_,_,_,_,_,_,_,_,b,_,_⟩ := (equivalent ..).mp h
    exact b.2.2.1
  unfold credit
  split
  · next h =>
    simp only [receives,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,direct_iff,List.all_eq_true,and_assoc] at h
    exact iff_of_true (k h.1) h
  · next h =>
    simp only [receives,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,direct_iff,List.all_eq_true,and_assoc] at h
    exact iff_of_false (Nat.lt_irrefl _) h

theorem once (v f t d cut) : credit v f t d cut ≤ f.debt.units := by
  unfold credit; split <;> omega

end Dogma.Deposit.Third
