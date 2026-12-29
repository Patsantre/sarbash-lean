import Dogma.GiftSeries




set_option autoImplicit false
namespace Dogma.GiftAgreement
open Replacement InnerGift



structure Terms where
  number : Key
  about : Bond
  payment : Item Delivery
  donor : Person
  donee : Person
  proposed : Moment
  deriving Repr, DecidableEq

structure Offer where
  terms : Terms
  intent : Bool
  proved : Moment
  reliable : Bool := true
  deriving Repr, DecidableEq

structure Paper where
  terms : Terms
  signer : Person
  accepts : Bool
  expressed : Moment
  proved : Moment
  reliable : Bool := true
  deriving Repr, DecidableEq



def fits (q : Request) (o : Offer) : Bool :=
  q.reason == .other && q.f.gift == none && q.f.own == none &&
  q.f.otherCompensation == 0 && o.reliable && o.intent &&
  o.terms.number != q.f.act.uid && o.terms.about == q.f.bond &&
  o.terms.payment == q.f.act && o.terms.donor == q.f.person &&
  o.terms.donee == q.f.bond.debtor &&
  o.terms.proposed.through q.f.act.time &&
  o.terms.proposed.through o.proved && o.proved.through q.cut

def Fits (q : Request) (o : Offer) :=
  q.reason = .other ∧ q.f.gift = none ∧ q.f.own = none ∧
  q.f.otherCompensation = 0 ∧ o.reliable = true ∧ o.intent = true ∧
  o.terms.number ≠ q.f.act.uid ∧ o.terms.about = q.f.bond ∧
  o.terms.payment = q.f.act ∧ o.terms.donor = q.f.person ∧
  o.terms.donee = q.f.bond.debtor ∧
  o.terms.proposed.through q.f.act.time = true ∧
  o.terms.proposed.through o.proved = true ∧ o.proved.through q.cut = true

theorem fits_iff (q o) : fits q o = true ↔ Fits q o := by
  simp only [fits,Fits,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]



def usable (q : Request) (o : Offer) (p : Paper) : Bool :=
  p.terms == o.terms && p.signer == o.terms.donee && p.reliable &&
  p.expressed.inside o.terms.proposed q.f.act.time &&
  p.expressed.through p.proved && p.proved.through q.cut

def Usable (q : Request) (o : Offer) (p : Paper) :=
  p.terms = o.terms ∧ p.signer = o.terms.donee ∧ p.reliable = true ∧
  o.terms.proposed.through p.expressed = true ∧
  p.expressed.through q.f.act.time = true ∧
  p.expressed.through p.proved = true ∧ p.proved.through q.cut = true

theorem usable_iff (q o p) : usable q o p = true ↔ Usable q o p := by
  simp only [usable,Usable,Moment.inside,Bool.and_eq_true,beq_iff_eq,and_assoc]

def reports (q : Request) (o : Offer) (ps : List Paper) (b : Bool) :=
  ps.any fun p => usable q o p && p.accepts == b

def Reports (q : Request) (o : Offer) (ps : List Paper) (b : Bool) :=
  ∃ p ∈ ps, Usable q o p ∧ p.accepts = b

theorem reports_iff (q o ps b) : reports q o ps b = true ↔ Reports q o ps b := by
  simp only [reports,Reports,List.any_eq_true,Bool.and_eq_true,usable_iff,beq_iff_eq]

def evidence (q : Request) (o : Offer) (ps : List Paper) : Evidence :=
  (if reports q o ps true then Evidence.yes else .unknown).meet
    (if reports q o ps false then Evidence.no else .unknown)

def Agreed (q : Request) (o : Offer) (ps : List Paper) (b : Bool) :=
  Reports q o ps b ∧ ¬ Reports q o ps (!b)

theorem fixed_iff (q o ps b) :
    evidence q o ps = Evidence.ofOption (some b) ↔ Agreed q o ps b := by
  simp only [evidence,Agreed,← reports_iff]
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> cases reports q o ps true <;> cases reports q o ps false <;> decide

theorem conflict_iff (q o ps) : evidence q o ps = .conflict ↔
    Reports q o ps true ∧ Reports q o ps false := by
  simp only [evidence,← reports_iff]
  cases reports q o ps true <;> cases reports q o ps false <;> decide

theorem missing_iff (q o ps) : evidence q o ps = .unknown ↔
    ¬ Reports q o ps true ∧ ¬ Reports q o ps false := by
  simp only [evidence,← reports_iff]
  cases reports q o ps true <;> cases reports q o ps false <;> decide

theorem possible_iff (q o ps b) :
    b ∈ (evidence q o ps).options ↔ ∀ p ∈ ps, Usable q o p → p.accepts=b := by
  have same : (∀ p ∈ ps, Usable q o p → p.accepts=b) ↔ ¬ Reports q o ps (!b) := by
    simp only [Reports,not_exists,not_and]
    have neg (a : Bool) : a ≠ (!b) ↔ a=b := by cases a <;> cases b <;> decide
    simp only [← ne_eq,neg]
  rw [same, Evidence.option_iff, ← reports_iff, evidence]
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> cases reports q o ps true <;> cases reports q o ps false <;> decide

theorem sameEvidence {ps rs : List Paper} (q o)
    (h : ∀ p, Usable q o p → (p ∈ ps ↔ p ∈ rs)) :
    evidence q o ps = evidence q o rs := by
  have e (b) : reports q o ps b = reports q o rs b := by
    apply Bool.eq_iff_iff.mpr
    rw [reports_iff,reports_iff]
    exact ⟨fun ⟨p,m,u,a⟩ => ⟨p,(h p u).mp m,u,a⟩,
           fun ⟨p,m,u,a⟩ => ⟨p,(h p u).mpr m,u,a⟩⟩
  rw [evidence,e true,e false]
  rfl

theorem laterProof {q : Request} {o ps b} (h : Reports q o ps b)
    {t : Moment} (le : q.cut.through t = true) : Reports {q with cut:=t} o ps b := by
  obtain ⟨p,m,⟨a,c,d,e,f,g,k⟩,v⟩ := h
  refine ⟨p,m,⟨a,c,d,e,f,g,?_⟩,v⟩
  change p.proved.through t = true
  simp only [Moment.through_iff] at le k ⊢
  omega

end Dogma.GiftAgreement
