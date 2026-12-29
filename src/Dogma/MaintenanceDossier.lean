import Dogma.MaintenanceShares
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Maintenance.Ordinary



structure Series where
  name : Key
  locality : Key
  scale : Key
  deriving Repr, DecidableEq
structure Context where
  previous : Series
  next : Series
  before : Moment
  now : Moment
  cut : Moment
  force : Evidence
  deriving Repr, DecidableEq

def Suitable (i : Context) := i.previous=i.next ∧
  i.before.earlier i.now=true ∧ i.now.through i.cut=true
instance (i : Context) : Decidable (Suitable i) := by unfold Suitable;infer_instance

structure FactsAt where
  lives : Bool
  byLaw : Bool
  distinctLaw : Bool
  deriving Repr, DecidableEq

def alternatives (z : Facts) (i : Context) :=
  i.force.options.bind fun a => z.legallyEstablished.options.bind fun b =>
    z.differentLaw.options.map (FactsAt.mk a b)

def Supported (z : Facts) (i : Context) (h : FactsAt) :=
  i.force.allows h.lives=true ∧ z.legallyEstablished.allows h.byLaw=true ∧
    z.differentLaw.allows h.distinctLaw=true

theorem alternatives_iff (z i h) : h ∈ alternatives z i ↔ Supported z i h := by
  simp only [alternatives,Supported,Joint.collect,List.mem_map,Evidence.option_iff]
  constructor
  · rintro ⟨a,p,b,k,c,j,rfl⟩;exact ⟨p,k,j⟩
  · rintro ⟨p,k,j⟩;exact ⟨_,p,_,k,_,j,rfl⟩

def confirmed (z : Facts) :=
  {z with legallyEstablished:=.yes,differentLaw:=.no}

inductive Evaluation where
  | outside
  | absent
  | unsuitable
  | byException
  | fixed (sum : Nat)
  | raised (amount : Portion)
  deriving Repr, DecidableEq

def parties (z : Facts) :=
  decide (0 < z.bond.units ∧ z.bond.debtor ≠ z.bond.creditor)

def evaluate (z : Facts) (i : Context) (h : FactsAt) : Evaluation :=
  if !subject {} z then .outside
  else if !h.lives then .absent
  else if !parties z then .unsuitable
  else if h.distinctLaw then .byException
  else if h.byLaw=true ∧ Suitable i ∧ Assured (confirmed z) then
    if z.oldIndex<z.newIndex then .raised (portion z) else .fixed z.bond.units
  else .unsuitable

def decideStep (z : Facts) (i : Context) :=
  (alternatives z i).map fun h => (h,evaluate z i h)

def Within (z : Facts) (i : Context) (h : FactsAt) :=
  Supported z i h ∧ h.lives=true ∧ h.distinctLaw=false ∧ h.byLaw=true ∧
  Suitable i ∧ Assured (confirmed z)

theorem legal (z i h y) : (h,y) ∈ decideStep z i ↔ Supported z i h ∧ evaluate z i h=y := by
  simp only [decideStep,List.mem_map,alternatives_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨q,x,rfl,e⟩;exact ⟨x,e⟩
  · rintro ⟨x,e⟩;exact ⟨_,x,rfl,e⟩

theorem excluded (z i h) :
    (h,.outside) ∈ decideStep z i ↔ Supported z i h ∧ ¬ Subject {} z := by
  rw [legal,←subject_iff]
  cases a : subject {} z <;> simp [evaluate,a]
  intro _
  repeat' first | split | simp

theorem exception_iff (z i h) :
    (h,.byException) ∈ decideStep z i ↔ Supported z i h ∧ Subject {} z ∧
    h.lives = true ∧ 0 < z.bond.units ∧ z.bond.debtor ≠ z.bond.creditor ∧
    h.distinctLaw = true := by
  rw [legal,←subject_iff]
  have q : parties z=true ↔ 0 < z.bond.units ∧ z.bond.debtor ≠ z.bond.creditor := by
    simp [parties]
  rw [← @and_assoc (0 < z.bond.units) _ _,←q]
  cases a : subject {} z <;> cases b : h.lives <;> cases p : parties z <;> cases d : h.distinctLaw <;>
    simp [evaluate,a,p,b,d] <;> (repeat' first | split | simp)

theorem required {z i h} (h0 : Within z i h) :
    subject {} z=true ∧ parties z=true := by
  have k := h0.2.2.2.2.2
  exact ⟨(subject_iff ..).mpr k.1,decide_eq_true ⟨k.2.2.2.2.2.1,k.2.2.2.2.2.2⟩⟩

theorem increase (z i h q) : (h,.raised q) ∈ decideStep z i ↔
    Within z i h ∧ z.oldIndex<z.newIndex ∧ portion z=q := by
  rw [legal]
  by_cases okay : subject {} z=true ∧ parties z=true
  · obtain ⟨g,p⟩ := okay
    unfold Within evaluate
    simp only [g,p,Bool.not_true,Bool.false_eq_true,if_false]
    cases h.lives <;> cases h.distinctLaw <;> simp only [Bool.not_true,Bool.not_false,
      if_true,Bool.false_eq_true,if_false] <;> (try split) <;> (try split) <;> simp_all [and_assoc] <;> omega
  · have k : ¬ Within z i h := fun d => okay (required d)
    cases g : subject {} z <;> cases p : parties z <;> cases b : h.lives <;> simp_all [evaluate]

theorem constant (z i h n) : (h,.fixed n) ∈ decideStep z i ↔
    Within z i h ∧ z.newIndex ≤ z.oldIndex ∧ z.bond.units=n := by
  rw [legal]
  by_cases okay : subject {} z=true ∧ parties z=true
  · obtain ⟨g,p⟩ := okay
    unfold Within evaluate
    simp only [g,p,Bool.not_true,Bool.false_eq_true,if_false]
    cases h.lives <;> cases h.distinctLaw <;> simp only [Bool.not_true,Bool.not_false,
      if_true,Bool.false_eq_true,if_false] <;> (try split) <;> (try split) <;> simp_all [and_assoc] <;> omega
  · have k : ¬ Within z i h := fun d => okay (required d)
    cases g : subject {} z <;> cases p : parties z <;> cases b : h.lives <;> simp_all [evaluate]

theorem projection (z i h c cost s) :
    (h,evaluate z i h) ∈ decideStep z i ∧ Within z i h ∧
    Periods.projected (confirmed z) c cost=some s ↔
    Within z i h ∧ Periods.mapped (confirmed z) c=true ∧
      ((∃ q n, (h,.raised q) ∈ decideStep z i ∧
          q.amount=n*q.parts ∧ Periods.accounts n cost=s) ∨
       (h,.fixed z.bond.units) ∈ decideStep z i ∧ Periods.accounts 100 cost=s) := by
  rw [Periods.projected_iff]
  constructor
  · rintro ⟨_,w,m,(⟨n,j,k⟩|⟨u,e⟩)⟩
    · obtain ⟨_,g,x⟩ := (up ..).mp ((increased_iff ..).mpr j)
      exact ⟨w,m,Or.inl ⟨_,n,(increase ..).mpr ⟨w,g,rfl⟩,x.symm,k⟩⟩
    · exact ⟨w,m,Or.inr ⟨(constant ..).mpr ⟨w,((flat ..).mp u).2,rfl⟩,e⟩⟩
  · rintro ⟨w,m,k⟩
    have a := w.2.2.2.2.2
    refine ⟨(legal ..).mpr ⟨w.1,rfl⟩,w,m,?_⟩
    rcases k with ⟨q,n,r,g,j⟩|⟨r,t⟩
    · obtain ⟨_,u,rfl⟩ := (increase ..).mp r
      exact Or.inl ⟨n,(increased_iff ..).mp ((up ..).mpr ⟨a,u,g.symm⟩),j⟩
    · exact Or.inr ⟨(flat ..).mpr ⟨a,((constant ..).mp r).2.1⟩,t⟩
end Dogma.Maintenance.Ordinary
