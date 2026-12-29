import Dogma.CessionEnvelope
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Cession.Bank.Remainder.Routes
open Mail



def after (f : File) (v : Nat) :=
  decideProof f.box f.rights.m f.now (f.rights.bargain.quantity-v) f.complete

def edge (f : File) (z : Whole.Range) (u : Nat) := after f (z.effective-u)

def checkEdges (f : File) (d : Defence) (z : Whole.Range) :=
  edge f z z.lowOld == d && edge f z z.highOld == d

theorem inside (f d z u v) (h : Whole.represents z u v)
    (ok : checkEdges f d z=true) : after f v=d := by
  simp only [checkEdges,Bool.and_eq_true,beq_iff_eq,edge] at ok
  unfold Whole.represents at h
  by_cases n : f.rights.bargain.quantity-v=0
  · have a : f.rights.bargain.quantity-(z.effective-z.lowOld)=0 := by omega
    simpa only [after,n,a] using ok.1
  have b : f.rights.bargain.quantity-(z.effective-z.highOld)≠0 := by omega
  simpa only [after,decideProof,if_neg n,if_neg b] using ok.2

theorem edge_iff (f d r n) : checkEdges f d (Whole.range r n)=true ↔
    ∀ u v, Whole.admissible r n u v → after f v=d := by
  constructor
  · exact fun ok u v h => inside f _ _ _ _ ((Whole.exact ..).mpr h) ok
  intro h
  obtain ⟨a,b,_⟩ := Whole.extremes r n
  simp only [checkEdges,Bool.and_eq_true,beq_iff_eq,edge]
  exact ⟨h _ _ ((Whole.exact ..).mp a),h _ _ ((Whole.exact ..).mp b)⟩

def Ready (f : File) := f.complete=.yes ∧
  ConsistentDates f.box f.rights.m f.payment.booked ∧ ConsistentDates f.box f.rights.m f.now

def ready (f : File) := f.complete==.yes &&
  sequenceOK f.box f.rights.m f.payment.booked && sequenceOK f.box f.rights.m f.now

theorem ready_iff (f) : ready f=true ↔ Ready f := by
  simp [ready,Ready,sequence_iff,and_assoc]

def Allowed (f : File) (r : Ticket) (q : Scope) (u v : Nat) :=
  ∃ k, Permitted f.box k f.payment.booked ∧
    Whole.admissible (caps f r k q) f.payment.amount u v

def permits (f : File) (r : Ticket) (q : Scope) (u v : Nat) :=
  (choices f r q).any fun z => fits z u v

theorem permits_iff (f r q u v) : permits f r q u v=true ↔ Allowed f r q u v := by
  simp only [permits,List.any_eq_true,choices_iff,fits,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨k,t,rfl⟩,h⟩
    exact ⟨k,t,(Whole.exact ..).mp h⟩
  rintro ⟨k,t,h⟩
  exact ⟨_,⟨k,t,rfl⟩,(Whole.exact ..).mpr h⟩

def witness (f : File) (r : Ticket) (q : Scope) :=
  let b := bounds f r q (sample f.box f.payment.booked none)
  (b.lowOld,b.effective-b.lowOld)

theorem existsSplit (f r q) :
    Allowed f r q (witness f r q).1 (witness f r q).2 := by
  refine ⟨_,trialAllowed _ _ none,?_⟩
  apply (Whole.exact ..).mp
  exact (Whole.extremes ..).1

def consensus (f : File) (r : Ticket) (q : Scope) : Option Defence :=
  let d := after f (witness f r q).2
  if (choices f r q).all (checkEdges f d) then some d else none

theorem consensus_iff (f r q d) :
    consensus f r q=some d ↔ ∀ u v, Allowed f r q u v → after f v=d := by
  have both (a : Defence) : (choices f r q).all (checkEdges f a)=true ↔
      ∀ u v, Allowed f r q u v → after f v=a := by
    rw [List.all_eq_true]
    constructor
    · rintro g u v ⟨k,t,h⟩
      exact (edge_iff ..).mp (g _ ((choices_iff ..).mpr ⟨k,t,rfl⟩)) u v h
    intro g z j
    obtain ⟨k,t,rfl⟩ := (choices_iff ..).mp j
    exact (edge_iff ..).mpr fun u v h => g u v ⟨k,t,h⟩
  simp only [consensus]
  constructor
  · split
    · rename_i h
      intro e
      rw [←Option.some.inj e]
      exact (both _).mp h
    simp
  intro h
  rw [h _ _ (existsSplit f r q),if_pos ((both _).mpr h)]

inductive Issue where | transfer | inventory | dates
  deriving DecidableEq, Repr

def review (f : File) (q : Scope) : Except Issue Ticket :=
  match enter f q with
  | none => .error .transfer
  | some r =>
    if f.complete≠.yes then .error .inventory
    else if ready f then .ok r else .error .dates

theorem review_iff (f q r) : review f q=.ok r ↔ enter f q=some r ∧ Ready f := by
  cases k : enter f q
  · simp [review,k]
  by_cases g : f.complete=.yes
  · cases a : ready f <;> simp [review,k,g,←ready_iff,a]
  · simp [review,k,g,Ready]

def common (f : File) (q : Scope) : Option Defence :=
  match review f q with
  | .error _ => none
  | .ok r => consensus f r q

def Possible (f : File) (q : Scope) (u v : Nat) :=
  Ready f ∧ ∃ r, enter f q=some r ∧ Allowed f r q u v

def allocation (f : File) (q : Scope) (u v : Nat) :=
  match review f q with
  | .error _ => false
  | .ok r => permits f r q u v

theorem allocation_iff (f q u v) : allocation f q u v=true ↔ Possible f q u v := by
  cases h : review f q with
  | error w =>
    simp only [allocation,h,Bool.false_eq_true,false_iff]
    rintro ⟨g,r,e,_⟩
    rw [(review_iff ..).mpr ⟨e,g⟩] at h; contradiction
  | ok r =>
    obtain ⟨k,g⟩ := (review_iff ..).mp h
    simp [allocation,h,permits_iff,Possible,k,g]

theorem common_iff (f q d) : common f q=some d ↔
    (∃ u v, Possible f q u v) ∧
    ∀ u v, Possible f q u v →
      Justified f.box f.rights.m f.now (f.rights.bargain.quantity-v) f.complete d := by
  cases h : review f q with
  | error w =>
    rw [common,h]
    constructor
    · intro bad; contradiction
    rintro ⟨⟨_,_,g,r,e,_⟩,_⟩
    rw [(review_iff ..).mpr ⟨e,g⟩] at h; contradiction
  | ok r =>
    obtain ⟨k,g⟩ := (review_iff ..).mp h
    have ex : ∃ u v, Possible f q u v := ⟨_,_,g,r,k,existsSplit f r q⟩
    rw [and_iff_right ex]
    simp [common,h,consensus_iff,Possible,k,g,after,decide_iff]

theorem missing (f q) (h : f.complete ≠ .yes) :
    common f q=none ∧ (∀ u v, allocation f q u v=false) ∧
      (∀ r, enter f q=some r → review f q=.error .inventory) := by
  cases k : enter f q <;> simp [common,allocation,review,k,h]

end Dogma.Cession.Bank.Remainder.Routes
