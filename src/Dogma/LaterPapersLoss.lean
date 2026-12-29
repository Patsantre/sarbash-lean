import Dogma.LaterPapersHistory




set_option autoImplicit false
namespace Dogma.Personal.LaterPapers
open Papers.Listing

structure Episode where
  basis : Key
  claimant : Person
  against : Person
  atTime : Moment
  papers : List Key
  gross : Nat
  covered : Nat
  related : Evidence
  deriving Repr, DecidableEq



inductive Silence where
  | unresolved | retainLoss
  deriving Repr, DecidableEq

inductive Ground where
  | withoutPact | supplementary | fixed (amount : Nat)
  deriving Repr, DecidableEq

def address (x : Input) (e : Episode) :=
  e.basis == x.b.payment.i.id && e.claimant == x.b.payment.i.surety &&
  e.against == x.b.payment.i.creditor && decide (e.papers ≠ []) &&
  EventKeys.distinct e.papers &&
  e.papers.all (fun k => (required x.view x.file).any (fun p => p.id == k))

def Addressed (x : Input) (e : Episode) :=
  e.basis = x.b.payment.i.id ∧ e.claimant = x.b.payment.i.surety ∧
  e.against = x.b.payment.i.creditor ∧ e.papers ≠ [] ∧ EventKeys.Unique e.papers ∧
  ∀ k ∈ e.papers, ∃ p, Needed x p ∧ p.id = k

theorem address_iff (x e) : address x e = true ↔ Addressed x e := by
  simp only [address,Addressed,Needed,required,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,EventKeys.distinct_iff,List.all_eq_true,List.any_eq_true,
    List.mem_filter,and_assoc]

def branch (k : Silence) (e : Episode) (r : Rule) : Option Ground :=
  let known := e.related == .yes || e.related == .no
  match r with
  | .usual _ => if known then some .withoutPact else none
  | .agreed a =>
    match a.pact.fixed with
    | some u => some (.fixed u)
    | none => if k == .retainLoss && known then some .supplementary else none

def Source (k : Silence) (e : Episode) (r : Rule) (g : Ground) : Prop :=
  match r, g with
  | .usual _, .withoutPact => e.related = .yes ∨ e.related = .no
  | .agreed a, .supplementary => a.pact.fixed = none ∧ k = .retainLoss ∧
      (e.related = .yes ∨ e.related = .no)
  | .agreed a, .fixed u => a.pact.fixed = some u
  | _, _ => False

theorem branch_iff (k e r g) : branch k e r = some g ↔ Source k e r g := by
  cases r with
  | usual _ => cases g <;> simp [branch,Source] <;> cases e.related <;> simp
  | agreed a => cases h : a.pact.fixed <;> cases g <;> simp [branch,Source,h] <;> cases e.related <;> simp



def omissions (s : Snapshot) (e : Episode) :=
  (s.left.filter fun p => decide (p.id ∈ e.papers)).length

def Breach (x : Input) (s : Snapshot) (e : Episode) :=
  s.rule.limit.earlier e.atTime = true ∧
  ∃ p, p.id ∈ e.papers ∧ Needed x p ∧ ¬ Handed x s.duty.right s.rule e.atTime p

theorem breach_iff (x s e) (h : state x e.atTime = some s) :
    (0 < omissions s e ∧ s.rule.limit.earlier e.atTime = true) ↔ Breach x s e := by
  have pos (ps : List Sheet) : 0 < ps.length ↔ ∃ p, p ∈ ps := by
    cases ps with
    | nil => simp
    | cons a as => exact ⟨fun _ => ⟨a,List.mem_cons_self ..⟩,fun _ => Nat.succ_pos _⟩
  rw [omissions,pos,and_comm]
  simp only [Breach,List.mem_filter,decide_eq_true_eq,left_iff _ _ _ _ h]
  exact and_congr_right fun _ => exists_congr fun _ => and_comm

theorem pairBreach (x : Input) (s : Snapshot) (e : Episode) (a b : Sheet) (pair : required x.view x.file = [a,b])
    (first : a.id ∈ e.papers) (second : b.id ∈ e.papers) :
    Breach x s e ↔ s.rule.limit.earlier e.atTime = true ∧
      (¬ Handed x s.duty.right s.rule e.atTime a ∨ ¬ Handed x s.duty.right s.rule e.atTime b) := by
  have needed (p : Sheet) : Needed x p ↔ p = a ∨ p = b := by
    have q : Needed x p ↔ p ∈ required x.view x.file := by simp [Needed,required,List.mem_filter]
    rw [q,pair]; simp
  unfold Breach
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,_,m,h⟩
    rcases (needed p).mp m with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨a,first,(needed a).mpr (.inl rfl),h⟩
    · exact ⟨b,second,(needed b).mpr (.inr rfl),h⟩

def fixedPart : Ground → Option Nat
  | .fixed u => some u
  | _ => none




def amount (s : Snapshot) (e : Episode) (g : Ground) :=
  Papers.due ⟨none,s.rule.limit,fixedPart g,e.gross - e.covered,e.related == .yes⟩
    e.atTime (omissions s e)

def Price (e : Episode) (g : Ground) (n : Nat) : Prop :=
  match g with
  | .fixed u => n = u
  | _ => if e.related = .yes then n + min e.covered e.gross = e.gross else n = 0

def SumAllowed (x : Input) (s : Snapshot) (e : Episode) (g : Ground) (n : Nat) :=
  (Breach x s e → Price e g n) ∧ (¬ Breach x s e → n = 0)

theorem amount_iff (x s e g n) (h : state x e.atTime = some s) :
    amount s e g = n ↔ SumAllowed x s e g n := by
  unfold amount Papers.due SumAllowed
  simp only [Option.getD_none]
  by_cases b : Breach x s e
  · rw [if_pos ((breach_iff _ _ _ h).mpr b)]
    cases g <;> by_cases rel : e.related = .yes <;>
      simp [b,Price,fixedPart,rel] <;> omega
  · rw [if_neg (fun c => b ((breach_iff _ _ _ h).mp c))]
    simp [b]
    exact eq_comm

def claim (x : Input) (e : Episode) (k : Silence) : Option (Snapshot × Ground × Nat) :=
  (state x e.atTime).bind fun s =>
    if address x e then (branch k e s.rule).map fun g => (s,g,amount s e g)
    else none



def report (x : Input) (e : Episode) (k : Silence) :=
  (state x x.b.cut,claim x e k)

def Allowed (x : Input) (e : Episode) (k : Silence) (s : Snapshot) (g : Ground) (n : Nat) :=
  History x e.atTime s ∧ Addressed x e ∧ Source k e s.rule g ∧ SumAllowed x s e g n

theorem claim_iff (x e k s g n) : claim x e k = some (s,g,n) ↔ Allowed x e k s g n := by
  unfold claim Allowed
  rw [Option.bind_eq_some,← state_iff,← address_iff,← branch_iff]
  constructor
  · rintro ⟨w,h,c⟩
    split at c
    · rename_i a
      obtain ⟨r,v,eq⟩ := Option.map_eq_some.mp c
      cases eq
      exact ⟨h,a,v,(amount_iff _ _ _ _ _ h).mp rfl⟩
    · cases c
  · rintro ⟨h,a,v,m⟩
    refine ⟨s,h,?_⟩
    rw [if_pos a,v,← (amount_iff _ _ _ _ _ h).mpr m]
    rfl

theorem report_iff (x e k now s g n) :
    report x e k = (some now,some (s,g,n)) ↔ History x x.b.cut now ∧ Allowed x e k s g n := by
  rw [report,Prod.mk.injEq,state_iff,claim_iff]

theorem open_iff (x e k) :
    claim x e k = none ↔ ¬ ∃ s g n, Allowed x e k s g n := by
  simp only [← claim_iff]
  cases claim x e k with
  | none => simp
  | some v => obtain ⟨s,g,n⟩ := v; simp

theorem earlierClaim (x : Input) (e : Episode) (k : Silence) (a : Term)
    (h : e.atTime.earlier a.pact.agreed = true) :
    claim {x with agreement := some a} e k = claim {x with agreement := none} e k := by
  simp only [claim,unchanged _ _ _ h]
  rfl



theorem loss_iff (x e k s g n) (pos : 0 < n) (loss : g = .withoutPact ∨ g = .supplementary) :
    claim x e k = some (s,g,n) ↔
      History x e.atTime s ∧ Addressed x e ∧ Source k e s.rule g ∧ Breach x s e ∧
      e.related = .yes ∧ e.covered + n = e.gross := by
  rw [claim_iff,Allowed]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  by_cases b : Breach x s e
  · rcases loss with rfl|rfl <;> by_cases rel : e.related = .yes <;>
      simp [SumAllowed,b,Price,rel] <;> omega
  · simp [SumAllowed,b,Nat.ne_of_gt pos]

theorem fixed_iff (x e k s u n) (pos : 0 < n) :
    claim x e k = some (s,.fixed u,n) ↔
      History x e.atTime s ∧ Addressed x e ∧ Source k e s.rule (.fixed u) ∧
      Breach x s e ∧ n = u := by
  rw [claim_iff,Allowed]
  by_cases b : Breach x s e <;> simp [SumAllowed,b,Price,Nat.ne_of_gt pos]

theorem oneLoss (x e k s g n) (h : claim x e k = some (s,g,n))
    (loss : g = .withoutPact ∨ g = .supplementary) :
    n ≤ e.gross - e.covered ∧ (0 < n → e.covered + n = e.gross) := by
  by_cases p : 0 < n
  · have eq := ((loss_iff _ _ _ _ _ _ p loss).mp h).2.2.2.2.2
    omega
  · omega


theorem oldExtra (b f es e a ps n)
    (only : ∀ p ∈ f.papers, p.id = e.paper → ∃ k, p.testifies = .extra k) :
    Delay.possible b f es e a ≠ some (ps,n) := by
  intro h
  obtain ⟨_,_,_,_,⟨p,m,i,j⟩,_⟩ := (Delay.allowance ..).mp h
  obtain ⟨k,w⟩ := only p m i
  rw [w] at j
  contradiction

theorem curedLater (x : Input) (e : Episode) (k : Silence) (a : Service)
    (later : e.atTime.earlier a.act.time = true) :
    claim {x with events := x.events ++ [a]} e k = claim x e k := by
  simp only [claim,laterVisit _ _ _ later]
  rfl


def allegation (x : Input) (e : Episode) (id : Key) : Delay.Allegation :=
  ⟨e.basis,id,e.atTime,x.ordinary,e.claimant,e.against,e.gross - e.covered,e.related⟩




theorem ordinaryCompat (x : Input) (e : Episode) (id : Key) (k : Silence)
    (now s : Snapshot) (n : Nat)
    (quote : x.view = .quotation) (absent : x.agreement = none)
    (today : state x x.b.cut = some now) (thenAt : state x e.atTime = some s)
    (one : e.papers = [id]) (addr : Addressed x e)
    (link : e.related = .yes ∨ e.related = .no) :
    Delay.possible x.b x.file (acts x) (allegation x e id) none = some (now.left,n) ↔
    claim x e k = some (s,.withoutPact,n) := by
  have same := sameDuty _ _ _ _ _ today thenAt
  have law := ordinaryRule _ _ _ thenAt absent
  have dossierNow := usualList _ _ today (ordinaryRule _ _ _ today absent)
  rw [quote] at dossierNow
  obtain ⟨_,filed,rule,rem⟩ := (state_iff ..).mp thenAt
  have left := (remainder_iff ..).mpr rem
  rw [pending,law,usualActs,quote] at left
  have basis := (branch_iff k e s.rule .withoutPact).mpr (by rw [law]; exact link)
  have eq : Delay.possible x.b x.file (acts x) (allegation x e id) none =
      some (now.left,amount s e .withoutPact) := by
    obtain ⟨a,b,c,_,_,all⟩ := addr
    obtain ⟨p,⟨m,r⟩,key⟩ := all id (by simp [one])
    rw [quote] at r
    refine (Delay.allowance ..).mpr ⟨now.duty.right,dossierNow,?_,?_,⟨p,m,key,r⟩,?_⟩
    · rw [same]
      exact rule.1
    · rw [same]
      exact ⟨a,b,c,filed.1,filed.2.1,link⟩
    · have predicate : (fun p : Sheet => decide (p.id ∈ e.papers)) = (fun p => p.id == id) := by
        funext p
        apply Bool.eq_iff_iff.mpr
        simp [one]
      rw [same,amount,omissions,predicate,← left,law]
      rfl
  rw [eq,claim,thenAt]
  simp [Option.bind,(address_iff ..).mpr addr,basis]

end Dogma.Personal.LaterPapers
