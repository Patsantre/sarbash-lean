import Dogma.ForfeitInfluence
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace Dogma.Forfeit.Law.Pressure
open Obligations.Penalty (Tariff)
open Writing (Offer Valid)



structure Response where
  proposal : Key
  text : Message
  byWhom : Person
  toWhom : Person
  accepts : Bool
  deriving Repr, DecidableEq

def assent (s : Situation) (m : Item Message) (r : Option (Item Response)) :=
  r.any fun j => j.deal==s.b.deal && j.uid != m.uid && j.what.proposal==m.uid &&
    j.what.text==m.what && j.what.byWhom==s.b.creditor && j.what.toWhom==s.b.debtor &&
    m.time.earlier j.time && j.time.through s.cut && j.what.accepts

def Accepted (s : Situation) (m : Item Message) (r : Option (Item Response)) :=
  ∃ j, r=some j ∧ j.deal=s.b.deal ∧ j.uid≠m.uid ∧ j.what.proposal=m.uid ∧
    j.what.text=m.what ∧ j.what.byWhom=s.b.creditor ∧ j.what.toWhom=s.b.debtor ∧
    m.time.earlier j.time=true ∧ j.time.through s.cut=true ∧ j.what.accepts=true

theorem assent_iff (s m r) : assent s m r=true ↔ Accepted s m r := by
  cases r <;> simp [assent,Accepted,Option.any,and_assoc]

def fixed (n : Nat) : Tariff := ⟨n,0,none⟩

theorem tariff_iff (n x) : (fixed n).boundedBy (fixed x)=true ↔ n ≤ x := by
  have exactValue (y : Nat) : (fixed y).scaledAt 0=y*10000 := by
    change y*10000+0*0=y*10000
    rw [Nat.zero_mul,Nat.add_zero]
  have daily : (fixed n).dailyBps=0 := rfl
  simp only [Tariff.boundedBy,daily,beq_self_eq_true,Bool.true_or,Bool.and_true,
    decide_eq_true_eq,exactValue]
  constructor
  · intro h; exact Nat.le_of_not_gt (fun g =>
      Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right g (by decide : 0<10000)) h)
  · exact Nat.mul_le_mul_right _

def offer (s : Situation) (m : Item Message) (r : Option (Item Response)) (f : Writing.Form) : Offer :=
  ⟨⟨m.what.fromParty,asProposed s m⟩,⟨s.b.creditor,assent s m r⟩,
   [(s.b,.delay)],.signed,f,true,fixed m.what.rate,true⟩

def status (s : Situation) (m : Item Message) (r : Option (Item Response))
    (f : Writing.Form) (p : Evidence) :=
  Writing.rule .author (project (offer s m r f) s.b .delay) s.b .delay p

theorem concurrence (s m r f) :
    Writing.agreed (project (offer s m r f) s.b .delay) s.b .delay=true ↔
    asProposed s m=true ∧ Accepted s m r := by
  rw [←assent_iff]
  simp [Writing.agreed,project,offer,within,and_assoc]
  intro h
  have j := ((proposal_iff ..).mp h).2.2.1
  simp [j]

theorem binding (s m r f) :
    Valid (project (offer s m r f) s.b .delay) s.b .delay ↔
    asProposed s m=true ∧ Accepted s m r ∧ f≠.oral := by
  rw [Writing.Valid,←Writing.agreed_iff,concurrence]
  simp [project,offer,and_assoc]

theorem valid_iff (s m r f p) :
    status s m r f p=.effective ↔
    asProposed s m=true ∧ Accepted s m r ∧ f≠.oral ∧ p=.yes := by
  simp only [status,Writing.effective,binding,and_assoc]

def amount (v : Writing.Reading) (s : Situation) (m : Item Message)
    (r : Option (Item Response)) (f : Writing.Form) (p : Evidence) :=
  decideCase v (some ⟨s.b,.delay,fixed s.original,.yes⟩) (some (offer s m r f)) s.b .delay p

theorem unchanged (s m r f p) (h : asProposed s m=true) :
    amount .author s m r f p=[floor (fixed s.original)] := by
  have g := ((proposal_iff ..).mp h).2.2.2.2.2
  exact minimumOnly _ _ _ _ _ rfl rfl ((tariff_iff ..).mpr (Nat.le_of_lt g))

theorem unresolved (s m r f p) (h : status s m r f p=.effective) :
    amount .citation s m r f p=[.reductionOpen] := by
  obtain ⟨z,k,j,rfl⟩ := (valid_iff ..).mp h
  have g := ((proposal_iff ..).mp z).2.2.2.2.2
  have a := (binding s m r f).mpr ⟨z,k,j⟩
  have e := (terms_iff .citation _ _ _ .yes ⟨.contract,(offer s m r f).tariff⟩).mpr ⟨a,rfl,rfl⟩
  have le := (tariff_iff ..).mpr (Nat.le_of_lt g)
  have gt := Bool.eq_false_iff.mpr (fun q => Nat.not_le_of_lt g ((tariff_iff ..).mp q))
  simp [amount,decideCase,Option.filter,enact,within,e,statutory,compare,
    show (offer s m r f).tariff=fixed m.what.rate from rfl,le,gt]
end Dogma.Forfeit.Law.Pressure
