import Dogma.VolunteerDefect




set_option autoImplicit false
namespace Dogma.Defects.OwnFault
open Actor Redress

structure Preparation where
  forKey : Key
  byWhom : Person
  lot : Key
  level : Nat
  deriving DecidableEq, Repr



structure Chain where
  bond : Bond
  article : Key
  ceiling : Nat
  pack : Item Preparation
  lot : Key
  delivery : Item Delivery
  finalLevel : Nat
  deriving DecidableEq, Repr

structure Input where
  c : Case
  complete : Bool
  purpose : Volunteer.Purpose
  chain : Chain


  lab : Fault.Finding

  expenseId : Option Key := none
  deriving DecidableEq, Repr

def consistent (x : Input) :=
  let s := x.chain
  let r := x.c.frame
  s.bond == r.principal && s.bond.object == Object.thing s.article &&
    s.delivery == r.proposal && s.delivery.what.units == s.bond.units &&
    s.pack.deal == s.bond.deal && s.pack.what.forKey == s.bond.key &&
    s.pack.what.byWhom == s.bond.debtor &&
    s.pack.what.lot == s.lot && s.pack.uid != s.delivery.uid &&
    (opened r).all (fun e => e.uid != s.pack.uid) &&
    s.pack.time.earlier s.delivery.time && x.c.delivered && x.c.defect &&
    decide (s.ceiling < s.finalLevel) && decide (s.pack.what.level ≤ s.finalLevel)

def History (x : Input) : Prop :=
  let s := x.chain
  let r := x.c.frame
  s.bond = r.principal ∧ s.bond.object = .thing s.article ∧
    s.delivery = r.proposal ∧ s.delivery.what.units = s.bond.units ∧
    s.pack.deal = s.bond.deal ∧ s.pack.what.forKey = s.bond.key ∧
    s.pack.what.byWhom = s.bond.debtor ∧
    s.pack.what.lot = s.lot ∧ s.pack.uid ≠ s.delivery.uid ∧
    (∀ e ∈ opened r, e.uid ≠ s.pack.uid) ∧
    s.pack.time.earlier s.delivery.time = true ∧ x.c.delivered = true ∧ x.c.defect = true ∧
    s.ceiling < s.finalLevel ∧ s.pack.what.level ≤ s.finalLevel

theorem history_iff (x) : consistent x = true ↔ History x := by
  simp [consistent,History,List.all_eq_true,and_assoc]

def Available (x : Input) : Prop :=
  let r := x.c.frame
  History x ∧ r.principal.debtor ≠ r.principal.creditor ∧
    x.purpose.about = r.principal ∧ x.purpose.delivery = r.proposal ∧
    x.purpose.noted.through x.purpose.delivery.time = true ∧
    r.proposal.time.through x.c.asOf = true ∧ x.complete = true ∧
    r.intact = true ∧ Outsider r ∧ ¬Commissioned r ∧ Same r

def entry (v : Reading) (x : Input) :=
  if consistent x then Volunteer.evaluate v x.c x.complete x.purpose else none

theorem entry_iff (v x y) :
    entry v x = some y ↔ Available x ∧ both v x.c = y := by
  simp only [entry,if_result,history_iff,Volunteer.evaluate,initiative_iff,Volunteer.supported,
    Available,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]

theorem defect_of_available (x) (h : Available x) : Bad x.c := by
  obtain ⟨a,_,_,_,_,t,_,_,_,_,q⟩ := h
  obtain ⟨b,o,_,_,_,_,_,_,_,_,_,k,d,_⟩ := a
  rw [b] at o
  exact ⟨k,d,by simp [o],by simp [o],q,t⟩




theorem book (v x) (h : Available x) :
    quality v x.c = some x.c.frame.proposal.what.giver ∧
    quality v x.c ≠ some x.c.frame.principal.debtor ∧
    ¬ Commissioned x.c.frame ∧
    (∀ p, delay x.c = some p ↔ x.c.separateLapse = true ∧
      x.c.deadline.earlier x.c.asOf = true ∧ x.c.frame.principal.debtor = p) := by
  have e := (entry_iff v x _).mpr ⟨h,rfl⟩
  obtain ⟨_,k⟩ := (if_result ..).mp e
  obtain ⟨_,_,_,n,ex,ok,l⟩ := Volunteer.independentDuty _ _ _ _ _ k
  exact ⟨(ok _).mpr ⟨defect_of_available x h,rfl⟩,ex,n,l⟩

inductive Source where
  | preparation
  | independent
  deriving Repr, DecidableEq

def ownIncident (x : Input) : Incident :=
  ⟨x.c.frame.principal,x.chain.pack.time,.defective⟩

def own (x : Input) :=
  if x.chain.ceiling < x.chain.pack.what.level then some (ownIncident x) else none



def isolate (x : Input) : Option Source :=
  if x.chain.delivery.time.through x.lab.atTime &&
      Fault.visible x.lab x.c.asOf == Evidence.yes then
    if x.chain.pack.what.level = 0 then some .independent
    else if x.chain.pack.what.level = x.chain.finalLevel then some .preparation
    else none
  else none

def Origin (x : Input) (g : Source) : Prop :=
  x.chain.delivery.time.through x.lab.atTime = true ∧
  x.lab.atTime.through x.c.asOf = true ∧ x.lab.fact = .yes ∧
    match g with
    | .preparation => x.chain.ceiling < x.chain.pack.what.level ∧
        x.chain.pack.what.level = x.chain.finalLevel
    | .independent => x.chain.pack.what.level = 0 ∧ x.chain.ceiling < x.chain.finalLevel

theorem isolate_iff (x g) (h : Available x) : isolate x = some g ↔ Origin x g := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,bound,_⟩ := h.1
  have visible : Fault.visible x.lab x.c.asOf = .yes ↔
      x.lab.atTime.through x.c.asOf = true ∧ x.lab.fact = .yes := by
    cases he : x.lab.atTime.through x.c.asOf <;> simp [Fault.visible,he]
  rw [isolate,if_result,Bool.and_eq_true,beq_iff_eq,visible]
  simp only [Origin,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  cases g <;> by_cases z : x.chain.pack.what.level = 0 <;>
    by_cases m : x.chain.pack.what.level = x.chain.finalLevel <;> simp [z,m] <;> omega

structure Assessment where
  forQuality : Option Person
  forDelay : Option Person
  ownBreach : Option Incident
  source : Option Source
  deriving DecidableEq, Repr

def inspect (v : Reading) (x : Input) :=
  (fun y => Assessment.mk y.1 y.2 (own x) (isolate x)) <$> entry v x

def Findings (x : Input) (a : Assessment) : Prop :=
  Available x ∧
  a.forQuality = some x.c.frame.proposal.what.giver ∧
  (∀ p, a.forDelay = some p ↔ x.c.separateLapse = true ∧
    x.c.deadline.earlier x.c.asOf = true ∧ x.c.frame.principal.debtor = p) ∧
  (∀ i, a.ownBreach = some i ↔ x.chain.ceiling < x.chain.pack.what.level ∧
    i = ⟨x.c.frame.principal,x.chain.pack.time,.defective⟩) ∧
  (∀ g, a.source = some g ↔ Origin x g)

theorem opt_ext {α : Type} {a b : Option α}
    (h : ∀ z, a = some z ↔ b = some z) : a = b := by
  cases a with
  | some z => exact ((h z).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some z => exact (h z).mpr rfl

theorem own_iff (x i) : own x = some i ↔ x.chain.ceiling < x.chain.pack.what.level ∧
    i = ⟨x.c.frame.principal,x.chain.pack.time,.defective⟩ := by
  rw [own,if_result,Option.some.injEq]
  exact and_congr Iff.rfl eq_comm

theorem inspect_iff (v x a) : inspect v x = some a ↔ Findings x a := by
  rw [inspect,Option.map_eq_some]
  constructor
  · rintro ⟨y,e,rfl⟩
    obtain ⟨h,rfl⟩ := (entry_iff ..).mp e
    obtain ⟨q,_,_,l⟩ := book v x h
    exact ⟨h,q,l,own_iff x,fun g => isolate_iff x g h⟩
  · obtain ⟨q,l,i,s⟩ := a
    rintro ⟨h,rfl,d,o,u⟩
    refine ⟨both v x.c,(entry_iff ..).mpr ⟨h,rfl⟩,?_⟩
    have hl : delay x.c = l := opt_ext fun p => (delay_iff ..).trans (d p).symm
    have hi : own x = i := opt_ext fun j => (own_iff ..).trans (o j).symm
    have hs : isolate x = s := opt_ext fun g => (isolate_iff x g h).trans (u g).symm
    simp [both,(book v x h).1,hl,hi,hs]

theorem readings (x) : inspect .context x = inspect .literal x :=
  opt_ext fun a => (inspect_iff .context x a).trans (inspect_iff .literal x a).symm




def sampled (x : Input) (n : Nat) : Input :=
  let p := x.chain.pack
  {x with chain := {x.chain with pack := {p with what := {p.what with level := n}}}}

theorem resample (x n) (h : Available x) (le : n ≤ x.chain.finalLevel) :
    Available (sampled x n) := by
  obtain ⟨⟨b,o,u,k,d,m,p,l,i,w,r,f,g,z,_⟩,rest⟩ := h
  exact ⟨⟨b,o,u,k,d,m,p,l,i,w,r,f,g,z,le⟩,rest⟩

theorem families (v x) (h : Available x)
    (after : x.chain.delivery.time.through x.lab.atTime = true)
    (seen : x.lab.atTime.through x.c.asOf = true) (lab : x.lab.fact = .yes) :
    let t := some x.c.frame.proposal.what.giver
    inspect v (sampled x x.chain.finalLevel) =
        some ⟨t,delay x.c,some (ownIncident x),some .preparation⟩ ∧
    inspect v (sampled x 0) = some ⟨t,delay x.c,none,some .independent⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,bound,_⟩ := h.1
  have d := resample x _ h (Nat.le_refl _)
  have t := resample x _ h (Nat.zero_le _)
  have id := (isolate_iff _ .preparation d).mpr ⟨after,seen,lab,bound,rfl⟩
  have it := (isolate_iff _ .independent t).mpr ⟨after,seen,lab,rfl,bound⟩
  have od := (own_iff (sampled x x.chain.finalLevel) (ownIncident x)).mpr ⟨bound,rfl⟩
  have ot : own (sampled x 0) = none := by simp [sampled,own]
  rw [inspect,inspect,(entry_iff v _ _).mpr ⟨d,rfl⟩,(entry_iff v _ _).mpr ⟨t,rfl⟩,
    id,it,od,ot]
  simp only [both,(book v _ d).1,(book v _ t).1]
  exact ⟨rfl,rfl⟩

end Dogma.Defects.OwnFault
