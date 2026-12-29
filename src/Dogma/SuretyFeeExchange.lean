import Dogma.SuretyFeeTerms




set_option autoImplicit false
namespace Dogma.SuretyFee
open Personal Personal.Promise Personal.Promise.Triangle
open Backing.Schedule (Plan)
open Exchange.Dependency (test fromTerm relation)



def undertaking (f : File) (p : Plan) : Bond :=
  let b := basis f.doc
  ⟨b.deed,f.lender.deal,b.deed,.agreement,b.third,p.price.creditor,.doAct,
    .money p.currency,min p.price.units (b.limit.getD p.price.units)⟩

def influenced (f : File) (p : Plan) (r : Row) :=
  Exchange.pair (fromTerm r.duty (undertaking f p) r.gate)



def Varies (r : Row) : Prop :=
  ∃ b m n, m ≤ r.duty.units ∧ n ≤ r.duty.units ∧
    test b m r.gate = false ∧ test b n r.gate = true

theorem influenced_iff (f p t) (h : Agreed f p t) (r) (mem : r ∈ f.lender.rows) :
    influenced f p r = true ↔ Varies r := by
  obtain ⟨deal,_,target,key,_,_,_,_,deb,cred,ref⟩ := h.2.2.2.2.1 r mem
  obtain ⟨_,_,_,_,_,_,_,_,_,diff,_⟩ := h.1
  rw [influenced,relation]
  constructor
  · rintro ⟨_,_,_,_,_,_,v⟩
    exact v
  · intro v
    exact ⟨by rw [target] at key; exact key, deal,
      by rw [deb,cred]; exact diff,deb,cred,ref,v⟩

theorem varies_positive (r) (v : Varies r) : 0 < r.duty.units := by
  obtain ⟨b,m,n,hm,hn,off,on⟩ := v
  have diff : m ≠ n := by intro e; rw [e,on] at off; contradiction
  omega



def Offered (f : File) (p : Plan) : Prop :=
  ∃ r ∈ f.lender.rows, Local f.doc p f.lender.deal r ∧ 0 < r.duty.units

def Dependent (f : File) (p : Plan) : Prop :=
  ∃ r ∈ f.lender.rows, Local f.doc p f.lender.deal r ∧ Varies r

theorem depends_requires_offer (f p) : Dependent f p → Offered f p := by
  rintro ⟨r,m,l,v⟩
  exact ⟨r,m,l,varies_positive _ v⟩

theorem offer_iff (f p) (h : Consistent f p) :
    Offered f p ↔ (∃ n, f.lender.amount = some n ∧ 0 < n) ∨ f.lender.kinds ≠ [] := by
  have any : Offered f p ↔ ∃ r ∈ f.lender.rows, 0 < r.duty.units := by
    constructor
    · rintro ⟨r,m,_,n⟩
      exact ⟨r,m,n⟩
    · rintro ⟨r,m,n⟩
      exact ⟨r,m,h.2.2.2.1 _ m,n⟩
  have kind : (∃ r ∈ f.lender.kinds, 0 < r.duty.units) ↔ f.lender.kinds ≠ [] := by
    constructor
    · rintro ⟨r,m,_⟩ e
      rw [e] at m
      contradiction
    · intro ne
      cases e : f.lender.kinds with
      | nil => contradiction
      | cons a as =>
        have m : a ∈ f.lender.kinds := by rw [e]; simp
        exact ⟨a,by simp,(h.2.2.2.2.2.2.1 a m).2⟩
  rw [any,← kind]
  cases c : f.lender.cash <;> simp [Sheet.rows,Sheet.amount,c,exists_or,and_or_right]



def evidence (closed found : Bool) : Evidence :=
  if found then .yes else if closed then .no else .unknown

def Describes (closed : Bool) (fact : Prop) : Evidence → Prop
  | .yes => fact
  | .no => closed = true ∧ ¬ fact
  | .unknown => closed = false ∧ ¬ fact
  | .conflict => False

theorem evidence_iff (c b) (q : Prop) (h : b = true ↔ q) (e) :
    evidence c b = e ↔ Describes c q e := by
  cases e <;> cases c <;> cases b <;> simp [evidence,Describes,← h]

structure Findings where
  stated : Option Nat
  provision : Evidence
  dependence : Evidence
  deriving DecidableEq, Repr

def findings (f : File) (p : Plan) : Findings :=
  ⟨f.lender.amount,
   evidence f.exhaustive (f.lender.rows.any (fun r => decide (0 < r.duty.units))),
   evidence f.exhaustive (f.lender.rows.any (influenced f p))⟩



def inspect (f : File) (p : Plan) (t : Moment) : Option Findings :=
  if check f p t then some (findings f p) else none

def Reading (f : File) (p : Plan) (z : Findings) : Prop :=
  f.lender.amount = z.stated ∧ f.surety.amount = z.stated ∧
  Describes f.exhaustive (Offered f p) z.provision ∧
  Describes f.exhaustive (Dependent f p) z.dependence

theorem findings_iff (f p t) (h : Agreed f p t) (z) :
    findings f p = z ↔ Reading f p z := by
  have a : f.lender.rows.any (fun r => decide (0 < r.duty.units)) = true ↔ Offered f p := by
    simp only [List.any_eq_true,decide_eq_true_eq,Offered]
    constructor
    · rintro ⟨r,m,n⟩
      exact ⟨r,m,h.2.2.2.2.1 _ m,n⟩
    · rintro ⟨r,m,_,n⟩
      exact ⟨r,m,n⟩
  have d : f.lender.rows.any (influenced f p) = true ↔ Dependent f p := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨r,m,v⟩
      exact ⟨r,m,h.2.2.2.2.1 _ m,(influenced_iff _ _ _ h r m).mp v⟩
    · rintro ⟨r,m,_,v⟩
      exact ⟨r,m,(influenced_iff _ _ _ h r m).mpr v⟩
  cases z
  simp only [findings,Reading,Findings.mk.injEq,evidence_iff _ _ _ a,
    evidence_iff _ _ _ d,← h.2.1,and_self_left]

theorem inspect_iff (f p t z) :
    inspect f p t = some z ↔ Agreed f p t ∧ Reading f p z := by
  by_cases h : Agreed f p t
  · simp [inspect,check_iff,h,findings_iff _ _ _ h]
  · simp [inspect,check_iff,h]

theorem rejected_iff (f p t) : inspect f p t = none ↔ ¬ Agreed f p t := by
  simp [inspect,check_iff]



theorem dependency_iff (f p t) :
    (∃ z, inspect f p t = some z ∧ z.dependence = .yes) ↔
    Agreed f p t ∧ ∃ r ∈ f.lender.rows, Varies r := by
  constructor
  · rintro ⟨⟨a,b,e⟩,h,rfl⟩
    obtain ⟨ok,_,_,_,d⟩ := (inspect_iff ..).mp h
    change Dependent f p at d
    obtain ⟨r,m,_,v⟩ := d
    exact ⟨ok,r,m,v⟩
  · rintro ⟨ok,r,m,v⟩
    obtain ⟨a,b,c,_⟩ := (findings_iff f p t ok _).mp rfl
    refine ⟨⟨_,_,.yes⟩,(inspect_iff ..).mpr ⟨ok,a,b,c,?_⟩,rfl⟩
    exact show Dependent f p from ⟨r,m,ok.2.2.2.2.1 _ m,v⟩



theorem absence_iff (f p t) :
    (∃ z, inspect f p t = some z ∧ z.provision = .no) ↔
    Agreed f p t ∧ f.exhaustive = true ∧ f.lender.amount.getD 0 = 0 ∧ f.lender.kinds = [] := by
  by_cases h : Agreed f p t
  · have q : ¬ Offered f p ↔ f.lender.amount.getD 0 = 0 ∧ f.lender.kinds = [] := by
      rw [offer_iff f p h.2]
      cases f.lender.amount <;> simp
    have r := (findings_iff f p t h _).mp rfl
    have e : (findings f p).provision = .no ↔ f.exhaustive = true ∧ ¬ Offered f p := by
      have part := r.2.2.1
      cases a : (findings f p).provision <;> rw [a] at part <;>
        simp [Describes] at part
      · simp [part.1]
      · simp [part]
      · exact iff_of_true rfl part
    simp [inspect,check_iff,h,e,q]
  · simp [inspect,check_iff,h]


theorem motives (f : File) (p t m a) :
    inspect {f with doc := {f.doc with motive := m, side := a}} p t = inspect f p t := rfl

end Dogma.SuretyFee
