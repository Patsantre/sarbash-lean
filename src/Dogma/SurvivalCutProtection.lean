import Dogma.SurvivalCutHistory
import Dogma.ForfeitSource
import Dogma.TwoInterests



set_option autoImplicit false
namespace Dogma.Accepted.SurvivalCut
open SurvivingLoss Redress
open Obligations.Penalty (Selected)
open Forfeit.Law.File (Page)
open Forfeit.Law.File.Source (Basis Due issue canClaim)
abbrev Papers := Forfeit.Law.File.Terms

def incident (f : File) : Incident := ⟨f.order.claim,f.order.due,.missing⟩

def LateReceipt (f : File) (t : Moment) :=
  Frame f t ∧ After.DeliveryAt {f with awards := []} t

def connection (f : File) (t : Moment) : Option (State × Incident) :=
  if entered f t && After.acceptedLate {f with awards := []} t then
    some (classify .acceptance f true,incident f)
  else none

theorem connection_iff (f t s i) :
    connection f t = some (s,i) ↔ LateReceipt f t ∧ s = .ended ∧ i = incident f := by
  unfold connection
  have ok : (entered f t && After.acceptedLate {f with awards := []} t) = true ↔
      LateReceipt f t := by rw [Bool.and_eq_true,entered_iff,After.accepted_iff]; rfl
  split
  · next h =>
    have r := ok.mp h
    have gone : classify .acceptance f true = .ended :=
      no_revival _ _ _ (After.ended r.2).1 f.awards
    simp [gone,r,eq_comm]
  · next h => simp [mt ok.mpr h]



theorem historical {f t s i} (h : connection f t = some (s,i)) :
    (⟨s,true,false,bothBefore f,true⟩ : Accepted.Result) ∈ answers .acceptance f t ∧
    Completion.read .delivery f t = [.noConclusion] ∧
    Delay.Edge.first (After.calendar f) (After.period f) t = true ∧
    i.debt = f.order.claim ∧ i.event = f.order.due ∧ i.kind = .missing := by
  obtain ⟨⟨frame,delivery⟩,rfl,rfl⟩ := (connection_iff ..).mp h
  have gone : classify .acceptance f true = .ended :=
    no_revival _ _ _ (After.ended delivery).1 f.awards
  have quoted := (After.ended delivery).2.2
  obtain ⟨_,_,_,_,_,good,_,late',_,yes⟩ := delivery
  change f.faulty = false at good
  change f.decision.what.finalReceipt = .yes at yes
  change f.order.due.earlier f.goods.act.time = true at late'
  refine ⟨?_,quoted,?_,rfl,rfl,rfl⟩
  · rw [answers,if_pos ((entered_iff ..).mpr frame),yes]
    change _ ∈ [Accepted.consequence .acceptance f true]
    simp [Accepted.consequence,gone,Accepted.late,late',good]
  · obtain ⟨a,units,_,_,_,_,_,_,later,seen,_⟩ := frame
    have pos : 0 < f.order.claim.units := units ▸ a.2.2.2
    have before : f.order.due.earlier t = true := by
      simp only [Moment.before_iff,Moment.through_iff] at late' later seen ⊢
      omega
    refine (Delay.Edge.first_iff ..).mpr ⟨before,pos,Nat.le_refl _,?_⟩
    intro n _ lt
    change n < f.order.claim.units at lt
    simp [Delay.openAt,Delay.paused,After.calendar,lt,late']

def faultAt (f : File) (t : Moment) (a : Fault.File) : Option Fault.Result :=
  if connection f t = some (.ended,a.breach) then
    some (if After.subsequent a then Fault.resolve .business .text a t else .inconsistent)
  else none

theorem fault_iff (q : Request) (t v) :
    faultAt q.file t q.fault = some v ↔ Scope q t ∧ Verdict q t v := by
  have link : connection q.file t = some (.ended,q.fault.breach) ↔ Scope q t := by
    rw [connection_iff]
    simp only [Scope,LateReceipt,Request.core,incident,true_and,and_assoc]
    generalize q.fault.breach = i
    cases i
    simp
  unfold faultAt
  split
  · next h =>
    by_cases j : After.subsequent q.fault = true <;>
      simp [link.mp h,Verdict,← After.subsequent_iff,j,eq_comm]
  · next h => simp [mt link.mpr h]

theorem common {q t m s v o} (h : review q t m = some (s,v,o)) :
    s = .ended ∧ connection q.file t = some (s,q.fault.breach) ∧
    faultAt q.file t q.fault = some v := by
  have k := projection q t m
  rw [h] at k
  have a : SurvivingLoss.assess q t = some (s,v,o.map Prod.fst) := k.symm
  obtain ⟨rfl,sc,j⟩ := (finding_iff ..).mp ⟨_,a⟩
  have r := (fault_iff ..).mpr ⟨sc,j⟩
  refine ⟨rfl,?_,r⟩
  unfold faultAt at r
  split at r
  · assumption
  · cases r




def page (f : File) (t : Moment) (a : Fault.File) (d : Papers) : Page :=
  let c := After.calendar f
  ⟨.author,d,c,⟨a,c.debt.units,Delay.Edge.first c (After.period f) t⟩,t⟩

def penalty (f : File) (t : Moment) (a : Fault.File) (d : Papers) (k : Basis) :=
  if (faultAt f t a).map Fault.liable = some .yes then issue (page f t a d) k else none

theorem penalty_iff (f t a d k z) :
    penalty f t a d k = some z ↔
      LateReceipt f t ∧ a.breach = incident f ∧ After.Later a ∧ Due (page f t a d) k z := by
  have key : connection f t = some (.ended,a.breach) ↔
      LateReceipt f t ∧ a.breach = incident f := by simp [connection_iff]
  constructor
  · intro h
    unfold penalty at h
    split at h
    · next y =>
      unfold faultAt at y
      split at y
      · next ok =>
        have later : After.subsequent a = true := by
          split at y
          · assumption
          · cases y
        exact ⟨(key.mp ok).1,(key.mp ok).2,(After.subsequent_iff ..).mp later,
          (canClaim ..).mp h⟩
      · cases y
    · cases h
  · rintro ⟨x,y,l,u⟩
    have due := (canClaim ..).mpr u
    obtain ⟨_,_,_,_,_,j⟩ := u
    have ok : Fault.liable (Fault.resolve .business .text a t) = .yes := j
    simp [penalty,faultAt,key.mpr ⟨x,y⟩,(After.subsequent_iff ..).mpr l,ok,due]



theorem outsideMoney (f : File) {k} (h : f.order.claim.object = .thing k) (view r n t reason) :
    ForcedUse.Interests.report view (After.calendar f) r n t reason = none := by
  simp [ForcedUse.Interests.report,After.calendar,Foreign.cashBond,h,Foreign.money]

structure Report where
  relation : Option (State × Incident)
  responsibility : Option Fault.Result
  tariff : Option Selected
  damages : Option Answer
  deriving DecidableEq



def inspect (f : File) (t : Moment) (a : Fault.File) (m : Terms) (d : Papers)
    (k : Basis) (x : Option Delay.Edge.Record) : Report :=
  ⟨connection f t,faultAt f t a,penalty f t a d k,x.bind fun y => review ⟨f,a,y⟩ t m⟩

theorem independent (f t a m d k x y) :
    let l := inspect f t a m d k x
    let r := inspect f t a m d k y
    l.relation = r.relation ∧ l.responsibility = r.responsibility ∧ l.tariff = r.tariff :=
  ⟨rfl,rfl,rfl⟩

theorem withoutDamage (q : Request) (t m d k v z) :
    let r := inspect q.file t q.fault m d k (some q.record)
    (r.damages = some (.ended,v,none) ∧ r.tariff = some z) ↔
      Scope q t ∧ Verdict q t v ∧ (¬∃ b, Title q t v b) ∧
      After.Later q.fault ∧ Due (page q.file t q.fault d) k z := by
  change (review q t m = some (.ended,v,none) ∧ penalty q.file t q.fault d k = some z) ↔ _
  rw [penalty_iff]
  constructor
  · rintro ⟨h,_,_,w,y⟩
    obtain ⟨_,u,v,n⟩ := (unproved ..).mp h
    exact ⟨u,v,n,w,y⟩
  · rintro ⟨u,g,n,w,y⟩
    have ans := (unproved q t m .ended v).mpr ⟨rfl,u,g,n⟩
    obtain ⟨x,_,j⟩ := (connection_iff ..).mp (common ans).2.1
    exact ⟨ans,x,j,w,y⟩



theorem sanctionSource {f t a d k z} (h : penalty f t a d k = some z) :
    Forfeit.Law.File.Source.ruleAt (page f t a d) .delay k = .chosen z ∧
    faultAt f t a = some (Fault.resolve .business .text a t) ∧
    Fault.liable (Fault.resolve .business .text a t) = .yes := by
  obtain ⟨r,i,l,g,seen,rule,_,_,ok⟩ := (penalty_iff ..).mp h
  have c := (connection_iff f t .ended a.breach).mpr ⟨r,rfl,i⟩
  have day := (historical c).2.2.1
  change Forfeit.Law.observed (Delay.Edge.first (After.calendar f) (After.period f) t)
     a.breach.kind = some g at seen
  rw [day,i] at seen
  have eq : Forfeit.Trigger.delay = g := Option.some.inj seen
  subst g
  exact ⟨rule,by simp [faultAt,c,(After.subsequent_iff ..).mpr l],ok⟩

def report (q : Request) (t : Moment) (m : Terms) (d : Papers) (k : Basis) :=
  inspect q.file t q.fault m d k (some q.record)



private theorem liftRows {q : Request} {t m} (d k) (g : Option Answer → Option Answer)
    {xs ys : List Wire}
    (l : Frame (q.withRows xs).file t) (r : Frame (q.withRows ys).file t)
    (same : review (q.withRows xs) t m = g (review (q.withRows ys) t m)) :
    report (q.withRows xs) t m d k =
      {report (q.withRows ys) t m d k with damages := g (review (q.withRows ys) t m)} := by
  have c : connection (q.withRows xs).file t = connection (q.withRows ys).file t := by
    have point (es) (h : Frame (q.withRows es).file t) :
        connection (q.withRows es).file t =
          (if After.acceptedLate q.core t then some (State.ended,incident q.file) else none) := by
      unfold connection
      rw [(entered_iff ..).mpr h,Bool.true_and]
      change (if After.acceptedLate q.core t then
        some (classify .acceptance (q.withRows es).file true,incident q.file) else none) = _
      by_cases ok : After.acceptedLate q.core t = true
      · have gone : classify .acceptance (q.withRows es).file true = .ended :=
          no_revival _ _ _ (After.ended ((After.accepted_iff ..).mp ok)).1 es
        rw [gone]
      · simp [ok]
    exact (point xs l).trans (point ys r).symm
  have a : faultAt (q.withRows xs).file t q.fault = faultAt (q.withRows ys).file t q.fault := by
    simp only [faultAt,c]
  have j : penalty (q.withRows xs).file t q.fault d k =
      penalty (q.withRows ys).file t q.fault d k := by
    unfold penalty
    rw [a]
    rfl
  change Report.mk _ _ _ (review (q.withRows xs) t m) =
    Report.mk _ _ _ (g (review (q.withRows ys) t m))
  rw [Report.mk.injEq]
  exact ⟨c,a,j,same⟩

theorem fullInsert {q t m xs ys e} (d k) (h : Valid q t m (xs ++ e :: ys)) :
    let prior := report (q.withRows (xs ++ ys)) t m d k
    report (q.withRows (xs ++ e :: ys)) t m d k =
      {prior with damages := prior.damages.map (update e (pays q t m e) (cutoff q t m).isSome)} :=
  liftRows d k (Option.map (update e (pays q t m e) (cutoff q t m).isSome))
    h.1 (trim h).1 (insertOne h)

theorem fullAcross {q t m xs ys us vs e} {u : Moment} (d k)
    (same : xs ++ ys = us ++ vs)
    (left : Valid q t m (xs ++ e :: ys))
    (right : Valid q t m (us ++ {e with time := u} :: vs))
    (loss : q.record.damage.atTime.earlier e.time = true)
    (prior : e.time.earlier q.file.goods.act.time = true)
    (later : q.file.goods.act.time.earlier u = true) (seen : u.through t = true)
    (openUntil : ∀ c, Effective q t m c → u.earlier c.time = true) :
    report (q.withRows (xs ++ e :: ys)) t m d k =
      report (q.withRows (us ++ {e with time := u} :: vs)) t m d k :=
  liftRows d k id left.1 right.1 (across same left right loss prior later seen openUntil)



theorem noGoodsBase (f : File) {id} (thing : f.order.claim.object = .thing id) (t a d) (z : Forfeit.Law.File.Ticket)
    (daily : 0 < z.title.chosen.tariff.dailyBps) :
    z ∉ Forfeit.Law.File.menu (page f t a d) := by
  intro h
  have cash := (Forfeit.Law.File.matched _ _ h).2.2 daily
  change f.order.claim.object = .money d.coin at cash
  rw [thing] at cash
  cases cash

end Dogma.Accepted.SurvivalCut
