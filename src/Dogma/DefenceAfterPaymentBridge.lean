import Dogma.DefenceAfterPaymentDecision


set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment
open Arrangement Arrangement.Source Portion
open Transfer.SuretyOutcome (Cover Joint)

theorem within_of_live {h d} (i : InForce h d h.raw.stop) (cut) : Within h d cut := by
  cases cut
  · exact i
  · trivial
  · exact i.1

theorem loss_iff (c a h x w v r d cut) :
    decideCase c a h x w v r d cut = some .lost ↔
    InForce h d r.time ∧ barred c a h x w v r d = some true := by
  rw [decision_iff,Meaning,barred_iff,eq_self_iff_true,true_iff]
  exact ⟨fun ⟨f,i,_,g⟩ => ⟨i,f,g⟩,
         fun ⟨i,f,g⟩ => ⟨f,i,within_of_live g.1.2.1 cut,g⟩⟩


theorem silent_iff (c a h x w v r d cut) (no : Omission.Absent h.raw) :
    decideCase c a h x w v r d cut = some .mayRaise ↔
      Frame c a h x r d ∧ InForce h d r.time ∧ Within h d cut := by
  rw [decision_iff,Meaning]
  refine ⟨fun ⟨f,i,l,_⟩ => ⟨f,i,l⟩,fun ⟨f,i,l⟩ => ⟨f,i,l,?_⟩⟩
  rintro ⟨_,n,_⟩
  have t := (trigger_iff f.2.2.2.2.1 w).mpr n
  rw [← Surplus.service,Omission.silent _ no w] at t
  contradiction



theorem fork_iff (c a h x w v r d) :
    (decideCase c a h x w v r d .payment = some .outside ∧
     decideCase c a h x w v r d .collection = some .mayRaise) ↔
    Frame c a h x r d ∧ InForce h d r.time ∧ ¬ InForce h d h.raw.stop := by
  rw [decision_iff,decision_iff,Meaning,Meaning,Within,Within]
  exact ⟨And.left,fun p => ⟨p,p.1,p.2.1,trivial,fun g => p.2.2 g.1.2.1⟩⟩

theorem disagree_iff (c a h x w v r d) :
    decideCase c a h x w v r d .payment ≠ decideCase c a h x w v r d .collection ↔
    Frame c a h x r d ∧ InForce h d r.time ∧ ¬ InForce h d h.raw.stop := by
  constructor
  · intro diff
    have yes : Frame c a h x r d := by
      by_cases ok : Frame c a h x r d
      · exact ok
      · exact (diff (((none_iff ..).mpr ok).trans ((none_iff ..).mpr ok).symm)).elim
    rw [decideCase,decideCase] at diff
    cases n : alive h d r.time <;> cases t : alive h d h.raw.stop
    · exact (diff (by cases barred c a h x w v r d <;> simp [resolve,n])).elim
    · exact (diff (by cases barred c a h x w v r d <;> simp [resolve,n])).elim
    · exact ⟨yes,(alive_iff ..).mp n,by rw [← alive_iff,t]; decide⟩
    · exact (diff (by cases barred c a h x w v r d <;> simp [resolve,within,t])).elim
  · intro p
    obtain ⟨l,u⟩ := (fork_iff c a h x w v r d).mpr p
    rw [l,u]; decide

theorem noDuty {h d} (u : ¬ InForce h d h.raw.stop ∨ ¬ Known h d h.raw.stop)
    (c birth ps ok x w v b) (i : instruct c birth ps ok h x w v = some b) :
    d ∉ b.instruction.mustTell ∧ d ∉ b.instruction.notTold := by
  have absent : ¬ Held h d := fun m => u.elim (· m.2.1) (· m.2.2)
  exact ⟨fun m => absent ((duty_iff ..).mp ⟨_,i,m⟩).2.2,
    fun m => absent ((omitted_iff i d).mp m).2.1⟩


theorem learnedLater {c a h x r d} (f : Frame c a h x r d)
    (u : InForce h d h.raw.stop) (i : InForce h d r.time)
    (k : ¬ Known h d h.raw.stop) (w v cut) :
    decideCase c a h x w v r d cut = some .mayRaise :=
  (decision_iff ..).mpr ⟨f,i,within_of_live u cut,fun g => k g.1.2.2⟩



def canUse (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) (cut : Cut) :=
  (decideCase c a h x w v r d cut).map (fun z => z == .mayRaise && knew h d r.time)

theorem use_iff (c a h x w v r d cut) :
    canUse c a h x w v r d cut = some true ↔ Frame c a h x r d ∧
      InForce h d r.time ∧ Within h d cut ∧ ¬ Forfeit c h w v d ∧ Known h d r.time := by
  simp only [canUse,Option.map_eq_some',Bool.and_eq_true,beq_iff_eq,knew_iff]
  constructor
  · rintro ⟨_,b,rfl,k⟩
    obtain ⟨f,i,t,u⟩ := (decision_iff ..).mp b
    exact ⟨f,i,t,u,k⟩
  · rintro ⟨f,i,t,u,k⟩
    exact ⟨.mayRaise,(decision_iff ..).mpr ⟨f,i,t,u⟩,rfl,k⟩



def outcome (b : Bool) : Outcome := if b then .mayRaise else .lost

theorem previous {c h d r} (reg : Registered c h) (m : Held h d)
    (i : InForce h d r.time) (a x w v cut) :
    decideCase c a h x w v r d cut =
      (contest c a (before c h) x w v r d).map outcome := by
  have old (k) : contest c a (before c h) x w v r d = some k ↔
      Frame c a h x r d ∧ (k = true ↔ ¬ Forfeit c h w v d) := by
    rw [contest_iff,Frame,Scope,facts_iff reg,held_iff,Title,Forfeit]
    simp only [m,m.1,reg,true_and,and_true,and_assoc]
    rfl
  have eq : contest c a (before c h) x w v r d =
      (barred c a h x w v r d).map Bool.not := by
    cases e : barred c a h x w v r d with
    | some k =>
      obtain ⟨f,g⟩ := (barred_iff ..).mp e
      apply (old (!k)).mpr
      exact ⟨f,by rw [← g]; cases k <;> decide⟩
    | none =>
      cases t : contest c a (before c h) x w v r d with
      | none => rfl
      | some k =>
        obtain ⟨f,g⟩ := (old k).mp t
        have h0 : (!k) = true ↔ Forfeit c h w v d := by
          cases k <;> simp at g ⊢ <;> exact g
        rw [(barred_iff ..).mpr ⟨f,h0⟩] at e
        contradiction
  rw [decideCase,eq]
  have live := (alive_iff ..).mpr i
  have time := (within_iff ..).mpr (within_of_live m.2.1 cut)
  cases barred c a h x w v r d with
  | none => rfl
  | some k => cases k <;> simp [resolve,outcome,time,live]



def Common (c : Cover) (h : History) :=
  Registered c h ∧
  (∀ d, Surplus.Available h.raw d → InForce h d h.raw.stop ∧ Known h d h.raw.stop) ∧
  (∀ e ∈ h.raw.told, said c h e = true) ∧ (∀ e ∈ h.raw.sent, attached c h e = true)

theorem unchanged {c h} (s : Common c h) : before c h = h.raw := by
  have fixed {α : Type} (xs : List α) (p : α → Bool) (ok : ∀ x ∈ xs, p x = true) :
      xs.filter p = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [List.filter,ok x (List.mem_cons_self ..),ih (fun y m => ok y (List.mem_cons_of_mem _ m))]
  have ok (d) (m : d ∈ h.raw.issues) : retain h d = true := by
    cases a : d.available.earlier h.raw.stop with
    | false => simp [retain,a]
    | true =>
      obtain ⟨l,k⟩ := s.2.1 d ⟨m,a⟩
      simp [retain,(alive_iff ..).mpr l,(knew_iff ..).mpr k]
  rw [before,fixed _ _ ok,fixed _ _ s.2.2.1,fixed _ _ s.2.2.2]

theorem oldInquiry {c h} (s : Common c h) (birth ps ok x w v) :
    instruct c birth ps ok h x w v = inquire c birth ps ok h.raw x w v := by
  rw [instruct,if_pos ((registered_iff ..).mpr s.1),unchanged s]

theorem oldAnswer {c h d r} (s : Common c h) (m : Surplus.Available h.raw d)
    (i : InForce h d r.time) (a x w v cut) :
    decideCase c a h x w v r d cut = (contest c a h.raw x w v r d).map outcome := by
  rw [previous s.1 ⟨m.1,s.2.1 d m⟩ i,unchanged s]

theorem stable (c a n h x w v r d cut)
    (same : OriginalReceipt.booked c (gross a n) = OriginalReceipt.booked c a) :
    decideCase c (gross a n) h x w v r d cut = decideCase c a h x w v r d cut := by
  rw [decideCase,decideCase,barred,barred,(Portion.stable c a n (before c h) w v same).1]
  rfl




theorem interval_iff (c a h x w v r d) :
    decideCase c a h x w v r d .payment ≠ decideCase c a h x w v r d .collection ↔
    Frame c a h x r d ∧ InForce h d r.time ∧
      (a.actual.time.through (h.dates d.id).arose = true ∨
       a.actual.time.through d.available = true) := by
  rw [disagree_iff]
  refine and_congr_right fun f => and_congr_right fun live => ?_
  have stop := f.2.2.2.2.2.2.1
  have future := f.2.2.1.2.1
  have ok (t) (e : (h.dates d.id).expires = some t) :
      a.actual.time.earlier t = true := Moment.trans future (live.2.2 t e)
  rw [stop,InForce,and_iff_left ok]
  simp only [Moment.before_iff,Moment.through_iff]
  omega




theorem identity {c a h x w v r d cut z}
    (k : decideCase c a h x w v r d cut = some z) :
    (h.dates d.id).ref = ⟨c.original,c.i.id,c.i.surety,x.call.uid⟩ ∧
    x.call.what.k = c.original.creditor ∧ x.call.what.p = c.i.surety ∧
    c.original.debtor = c.i.debtor ∧ c.i.activeOn x.call.time.day = true ∧
    c.i.activeOn a.actual.time.day = true ∧
    a.actual.what.giver = c.i.surety ∧ a.actual.what.recipient = c.original.creditor ∧
    a.actual.what.forKey = c.original.key ∧ a.actual.deal = c.original.deal ∧
    a.actual.what.object = c.original.object ∧ h.raw.stop = a.actual.time ∧
    a.actual.time.earlier r.time = true ∧ r.time.through a.cut = true ∧
    r.what = {c.original with creditor := c.i.surety, units := OriginalReceipt.booked c a} ∧
    r.what.units ≤ x.call.what.qty ∧
    r.what.units + (a.actual.what.units - OriginalReceipt.booked c a) = a.actual.what.units ∧
    ∃ n z0, OriginalReceipt.transfer c a = some z0 ∧ z0.date = a.actual.time ∧
      z0.terms = c.terms ∧ z0.successor = r.what ∧
      Received c.original a.actual.time a.previous n ∧
      n + z0.held + r.what.units = c.original.units := by
  obtain ⟨⟨reg,p,l,m,f,b,s,limit,_,bond⟩,_⟩ := (decision_iff ..).mp k
  obtain ⟨y,t,units⟩ := (OriginalReceipt.grounded_iff ..).mpr b
  obtain ⟨right,date,terms,_,amt,_,_,paid,n,rec,total⟩ := OriginalReceipt.amounts t
  obtain ⟨_,giver,target,deal,key,obj,_⟩ := OriginalReceipt.payment t
  have eq : y.successor = r.what := by rw [right,← amt,units]; exact bond.symm
  have link := (reg.2.1 d m).1
  have who := ((selected ..).mp f.names.2.2.2.1).1
  have atPay := ((Transfer.title ..).mp (OriginalReceipt.titleFacts t)).1.2.2.2.2.2.1
  obtain ⟨id,_,time,creditor,surety,_,_,_,price,_⟩ := p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,active,_⟩ := f.names
  rw [units] at total paid
  exact ⟨by rw [id]; exact link,creditor,surety,who,by rw [time]; exact active,
    atPay,giver,target,key,deal,obj,s,l.2.1,l.2.2.1,eq.symm.trans right,
    by rw [price]; exact limit,paid,n,y,t,date,terms,eq,rec,total⟩



structure Comparison where
  prior : Surplus.Brief
  knewBefore : Bool
  liveBefore : Bool
  knowsNow : Bool
  liveNow : Bool
  priorLoss : Bool
  payment : Outcome
  collection : Outcome
  origin : Outcome
  deriving Repr, DecidableEq

def examine (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) : Option Comparison := do
  let b ← instruct c a.birth a.previous a.complete h x w v
  let k ← barred c a h x w v r d
  return ⟨b,knew h d a.actual.time,alive h d a.actual.time,knew h d r.time,alive h d r.time,k,
    resolve h d r.time .payment k,resolve h d r.time .collection k,resolve h d r.time .origin k⟩

theorem examine_iff (c a h x w v r d z) :
    examine c a h x w v r d = some z ↔
    Frame c a h x r d ∧ z.prior = Surplus.brief c a.previous (before c h) w v ∧
    (z.knewBefore = true ↔ Known h d a.actual.time) ∧
    (z.liveBefore = true ↔ InForce h d a.actual.time) ∧
    (z.knowsNow = true ↔ Known h d r.time) ∧
    (z.liveNow = true ↔ InForce h d r.time) ∧
    (z.priorLoss = true ↔ Forfeit c h w v d) ∧
    Meaning c h w v r d .payment z.payment ∧
    Meaning c h w v r d .collection z.collection ∧
    Meaning c h w v r d .origin z.origin := by
  simp only [examine,bind,Option.bind_eq_some,pure,Option.some.injEq]
  constructor
  · rintro ⟨b,p,k,g,rfl⟩
    obtain ⟨f,e⟩ := (barred_iff ..).mp g
    exact ⟨f,((instruct_iff ..).mp p).2,knew_iff ..,alive_iff ..,knew_iff ..,alive_iff ..,e,
      (resolve_iff e _).mp rfl,(resolve_iff e _).mp rfl,(resolve_iff e _).mp rfl⟩
  · rintro ⟨f,b,s,t,u,n,k,g,l,o⟩
    have bool (x y : Bool) (p : x = true ↔ y = true) : y = x := by
      cases x <;> cases y <;> simp at p ⊢
    refine ⟨z.prior,(instruct_iff ..).mpr ⟨⟨f.1,f.2.1,f.2.2.2.2.1⟩,b⟩,
      z.priorLoss,(barred_iff ..).mpr ⟨f,k⟩,?_⟩
    rw [bool _ _ (s.trans (knew_iff ..).symm),bool _ _ (t.trans (alive_iff ..).symm),
      bool _ _ (u.trans (knew_iff ..).symm),bool _ _ (n.trans (alive_iff ..).symm),
      (resolve_iff k _).mpr g,(resolve_iff k _).mpr l,(resolve_iff k _).mpr o]

theorem examine_none_iff (c a h x w v r d) :
    examine c a h x w v r d = none ↔ ¬ Frame c a h x r d := by
  constructor
  · intro no f
    have inst := (instruct_iff c a.birth a.previous a.complete h x w v _).mpr
      ⟨⟨f.1,f.2.1,f.2.2.2.2.1⟩,rfl⟩
    rw [examine,inst] at no
    cases e : barred c a h x w v r d with
    | none => exact (none_iff c a h x w v r d .collection).mp (by rw [decideCase,e]; rfl) f
    | some k => simp [e] at no
  · intro bad
    cases e : examine c a h x w v r d with
    | none => rfl
    | some z => exact (bad ((examine_iff ..).mp e).1).elim

end Dogma.Personal.Alert.AfterPayment
