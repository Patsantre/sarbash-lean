import Dogma.ChildPricePayment



set_option autoImplicit false
namespace Dogma.Plural.Farm.ChildPrice
open Mandate (Cash)
open Verification (Confirmation)
open Verification.Company (Notice)


structure Dispatch where
  document : Key
  sent : Item Confirmation
  delivered : Option Moment
  deriving Repr, DecidableEq

def receivedNotice (w : Writing) (d : Dispatch) : Option Notice := do
  let u ← d.delivered
  if w.grant.signed.through d.sent.time && d.sent.time.through u then
    some ⟨d.document,{d.sent with time := u}⟩
  else none

theorem received_iff (w d n) : receivedNotice w d = some n ↔
    ∃ u, d.delivered = some u ∧ w.grant.signed.through d.sent.time = true ∧
      d.sent.time.through u = true ∧ n = ⟨d.document,{d.sent with time := u}⟩ := by
  cases h : d.delivered with
  | none => simp [receivedNotice,h]
  | some u =>
    simp only [receivedNotice,h,bind,Option.bind,Bool.and_eq_true]
    simp only [Option.some.injEq,exists_eq_left']
    split
    · next z => simp [z.1,z.2]; exact eq_comm
    · next z =>
      simp
      exact fun a b => (z ⟨a,b⟩).elim

structure Showing where
  paper : Writing
  time : Moment
  identified : Bool
  direct : Bool
  byContract : List Person
  byLaw : Bool
  answers : List Dispatch
  deriving Repr, DecidableEq



def showing (c : Case) (u : Showing) : Verification.CitizenWait.File :=
  let b := c.sale.route c.who.other
  let w := u.paper
  let p : Verification.Presentation :=
    ⟨b,w.grant.representative,c.sale.name c.who,u.identified,u.time,.simple,w.signature,
      false,u.byLaw,u.direct,u.byContract,true⟩
  ⟨w.grant,p,w.personalSigned,.document,[],u.answers.bind (fun d => (receivedNotice w d).toList),
    ⟨b,u.time,[],[]⟩⟩

def pending (c : Case) (u : Showing) (t : Moment) :=
  matchesExample c.sale t && decide (Entry.document u.paper ∈ c.inventory.rows) &&
    !u.paper.grant.firm && u.paper.issued.through u.time &&
    Verification.CitizenWait.canDefer (showing c u) t

def Confirmed (c : Case) (u : Showing) (t : Moment) :=
  ∃ d ∈ u.answers, ∃ r, d.delivered = some r ∧
    u.paper.grant.signed.through d.sent.time = true ∧ d.sent.time.through r = true ∧
    Verification.CitizenWait.Reply (showing c u) t ⟨d.document,{d.sent with time := r}⟩

theorem confirmation_iff (c u t) :
    Verification.CitizenWait.received (showing c u) t = true ↔ Confirmed c u t := by
  rw [Verification.CitizenWait.reply_iff]
  change (∃ n ∈ u.answers.bind (fun d => (receivedNotice u.paper d).toList), _) ↔ _
  have member (v : Option Notice) (n : Notice) : n ∈ v.toList ↔ v = some n := by
    cases v <;> simp [eq_comm]
  simp only [Joint.collect,member,received_iff]
  constructor
  · rintro ⟨n,⟨d,m,r,h,a,b,rfl⟩,k⟩
    exact ⟨d,m,r,h,a,b,k⟩
  · rintro ⟨d,m,r,h,a,b,k⟩
    exact ⟨_,⟨d,m,r,h,a,b,rfl⟩,k⟩



theorem pending_iff (c u t) : pending c u t = true ↔
    Adults c.sale t ∧ Entry.document u.paper ∈ c.inventory.rows ∧
    u.paper.grant.firm = false ∧ u.paper.issued.through u.time = true ∧
    Verification.CitizenWait.Face (showing c u) t ∧ u.byLaw = false ∧ u.direct = false ∧
    u.paper.grant.representative ∉ u.byContract ∧ ¬ Confirmed c u t := by
  simp only [pending,Bool.and_eq_true,example_iff,decide_eq_true_eq,Bool.not_eq_true,
    Verification.CitizenWait.canDefer_iff,Verification.CitizenWait.Right,
    ← confirmation_iff,Verification.CitizenWait.reply_iff,and_assoc]
  simp [showing]



theorem single_document (c : Case) (w : Writing) (a : Act) (t : Moment)
    (one : c.inventory.rows = [.document w]) :
    established c t a = some true ↔ Adults c.sale t ∧
      Written w (question c.sale c.who a) t ∧ w.signature = .yes := by
  rw [established_iff]
  simp [Certain,Witness,one,Entry.proof,exhaustive,Applies]
  cases w.signature <;> simp




structure Termination where
  paper : Writing
  knew : Bool
  shouldKnow : Bool
  shown : Bool
  deriving Repr, DecidableEq

def prior (c : Case) (t : Moment) (d : Termination) :=
  let w := d.paper
  decide (Entry.document w ∈ c.inventory.rows) && w.signature == .yes &&
    w.fits (question c.sale c.who .accept) w.issued && w.grant.expires.any (·.through t)

def PriorAuthority (c : Case) (t : Moment) (d : Termination) :=
  Entry.document d.paper ∈ c.inventory.rows ∧ d.paper.signature = .yes ∧
    Written d.paper (question c.sale c.who .accept) d.paper.issued ∧
    ∃ u, d.paper.grant.expires = some u ∧ u.through t = true

theorem prior_iff (c t d) : prior c t d = true ↔ PriorAuthority c t d := by
  cases h : d.paper.grant.expires <;>
    simp [prior,PriorAuthority,writing_iff,Option.any,h,and_assoc]

def routeFile (c : Case) (y : Nat) (d : Option Termination) : Recipient.File :=
  let b := {c.sale.route c.who.other with units := y}
  let ms : List Recipient.Mandate := match d with
    | none => []
    | some k => [⟨c.sale.name c.who,b.creditor,b.key,b.deal,.revoked k.knew k.shouldKnow k.shown⟩]
  ⟨b,ms,[],false⟩

def excess (e : Cash) (x : Nat) : Cash := {e with what := {e.what with units := e.what.units-x}}






def follow (c : Case) (e : Cash) (d : Option Termination) (later : List Cash) (t : Moment) :=
  if (c.sale.route c.who).direct e && e.time.through t &&
      established c e.time .accept == some false && d.all (prior c e.time) then
    (portions c).bind fun xy =>
      if xy.1 < e.what.units ∧ e.what.units ≤ c.sale.price then
        Recipient.routed .author (routeFile c xy.2 d) (excess e xy.1)
          (Trace.snapshot later e.deal t) t
      else none
  else none

theorem follow_iff (c e d later t z) : follow c e d later t = some z ↔
    Qualifies (c.sale.route c.who) e ∧ e.time.through t = true ∧
    Certain c e.time .accept false ∧ (∀ k, d = some k → PriorAuthority c e.time k) ∧
    ∃ x y, Shares c x y ∧ x < e.what.units ∧ e.what.units ≤ c.sale.price ∧
      Recipient.Accounted .author (routeFile c y d) (excess e x)
        (Trace.snapshot later e.deal t) t z := by
  have all : d.all (prior c e.time) = true ↔ ∀ k, d = some k → PriorAuthority c e.time k := by
    cases d <;> simp [Option.all,prior_iff]
  have cond {α : Type} (p : Prop) [Decidable p] (r : Option α) (a : α) :
      (if p then r else none) = some a ↔ p ∧ r = some a := by
    split <;> simp_all
  simp only [follow,cond,Bool.and_eq_true,beq_iff_eq,all,direct_iff,established_iff,
    Option.bind_eq_some,Recipient.routed_iff,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨x,y⟩,m,k⟩
    exact ⟨x,y,(portions_iff ..).mp m,k⟩
  · rintro ⟨x,y,m,k⟩
    exact ⟨(x,y),(portions_iff ..).mpr m,k⟩

theorem protection_iff {c : Case} {e : Cash} (x y : Nat) (k : Termination)
    (h : Adults c.sale e.time) (a : Qualifies (c.sale.route c.who) e) :
    Recipient.atSource .author (routeFile c y (some k)) (excess e x) = true ↔
      k.knew = false ∧ k.shouldKnow = false := by
  have who : e.what.recipient = c.sale.name c.who := a.2.2.1.2.1.symm
  have distinct := (independent h c.who).1
  simp [Recipient.atSource,routeFile,excess,who,Sale.route,File.route,distinct,
    Recipient.empowered,Recipient.Capacity.onDate,Recipient.protectedBy]

theorem neverTwice {c e d later t z} (k : follow c e d later t = some z) :
    ∃ x y, Shares c x y ∧ pay c e = some ⟨x,x,x,e.what.units-x,y⟩ ∧
      x+z.credited+z.extra ≤ e.what.units ∧ z.credited+z.openAmount = y := by
  obtain ⟨a,g,absent,_,x,y,m,lo,_,r⟩ := (follow_iff ..).mp k
  have n := Recipient.noDuplicate _ _ _ _ _ _ ((Recipient.routed_iff ..).mpr r)
  change z.credited + z.extra ≤ e.what.units-x at n
  have closed : z.credited + z.openAmount = y := by
    obtain ⟨_,_,_,_,_,_,w⟩ := r
    by_cases h : Recipient.Protected .author (routeFile c y d) (excess e x)
    · exact ((w g).1 h).1
    · exact ((w g).2 h).1
  refine ⟨x,y,m,?_,by omega,closed⟩
  have s := total m
  simp [pay,(direct_iff ..).mpr a,(portions_iff ..).mpr m,(established_iff ..).mpr absent,
    bind,Option.bind,figures,settle,Nat.min_eq_left (Nat.le_of_lt lo)]
  omega

end Dogma.Plural.Farm.ChildPrice
