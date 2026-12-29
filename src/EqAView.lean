import EqAIndex
set_option autoImplicit false
namespace Compare.A
open Life Life.Model
open Life.Transfer (Pact Evidence Result Phase)
open Obligations.DebtAssumption (Decision Finding Mode Signers Clause)
open Obligations.Surety (Moment)



structure Core where
  debt : Nat
  creditor : Nat
  original : Nat
  incoming : Nat
  agreement : Option Nat
  participants : Option (List Nat)
  agreed : Option Moment
  effective : Option Moment
  basis : Sum Finding Phase
  active : Option Bool
  owesN : Option Bool
  deriving DecidableEq

structure View where
  core : Core
  owesD : Option Bool
  exited : Option Bool
  kind : Option Transfer.Mode
  deriving DecidableEq

def basisOld (x : Dossier) (e : Evidence) (d : Decision) : Sum Finding Phase :=
  match d.finding with
  | .notAgreed => .inr .noAgreement
  | .noConsent => .inr .noConsent
  | .notBusiness => .inr .outsideBusiness
  | .awaitingNotice => .inr (if (e.sentTo x.a.ref.creditor).isEmpty then .waitingDispatch else .waitingReceipt)
  | .transferred =>
    if x.a.signers == .creditorAndIncoming then
      .inr (.acceptance ⟨x.a.clause == .subsidiary,x.a.clause == .release,d.releaseDeclined⟩)
    else .inr .replacement
  | detail => .inl detail

def kindOld (x : Dossier) (d : Decision) : Option Transfer.Mode :=
  match d.mode with
  | .originalOnly => none
  | .replacement => if x.a.signers == .creditorAndIncoming then some .released else none
  | .solidary => some .solidary
  | .subsidiary => some .subsidiary

def oldView (x : Dossier) (e : Evidence) (d : Decision) : View :=
  let r := x.a.ref
  ⟨⟨r.debt,r.creditor,r.original,r.incoming,d.agreed.map (fun _ => r.agreement),
    d.agreed.map (fun _ => x.a.participants),d.agreed,d.effective,basisOld x e d,
    some (d.finding == .transferred),some d.mode.owesIncoming⟩,
    some d.mode.owesOriginal,some (!d.mode.owesOriginal),kindOld x d⟩

def zView (z : Result) : View :=
  let t := z.terms
  ⟨⟨t.debt,t.creditor,t.original,t.incoming,z.evidence.pacts.head?.map (fun a => a.src.id),
    z.parties?.map (fun a => [a.first,a.incoming]),
    z.evidence.pacts.head?.map (fun a => stamp a.src),z.activation?.map stamp,
    .inr z.phase,z.active,z.incoming⟩,z.original,z.exited,z.mode?⟩

def obsOld (h : History) (q : Moment) :=
  (runOld h q).map (oldView (encodeOld h q) (events h))
def obsZ (i : Input) := (evaluate i).map (fun a => zView a.transfer)



def Represented (p : Rules) (e : Evidence) : Prop :=
  ∀ a ∈ e.pacts, match a.route with
  | .originalAndIncoming =>
    a.subsidiary = false ∧ a.offered = false ∧
      ∀ m ∈ e.consents, m.precedes a.src = true ∧ p.contractualConsent = true
  | .creditorAndIncoming => ¬ (a.subsidiary = true ∧ a.offered = true)

def Reading (p : Rules) (s o v : Bool) : Prop :=
  (s = true → p.wording = .contextual) ∧
  (o = true → v = false → p.release = .establishedUnlessDeclined ∧ p.wording = .contextual) ∧
  (v = true → p.afterRefusal = .residual)

def Aligned (t : Terms) (p : Rules) (e : Evidence) : Prop :=
  ∀ a ∈ e.pacts, a.route = .creditorAndIncoming → t.business = true →
    Reading p a.subsidiary a.offered (objection e).isSome

def Domain (t : Terms) (p : Rules) (e : Evidence) : Prop :=
  Represented p e ∧ Aligned t p e



def Compared (o z : View) (condition : Prop) : Prop :=
  o.core = z.core ∧
    (o.owesD = z.owesD ∨ z.owesD = none) ∧
    (o.exited = z.exited ∨ z.exited = none) ∧
    (o = z ↔ condition)

theorem compared_eq {o z : View} {condition : Prop} (eq : o = z) (c : condition) :
    Compared o z condition :=
  ⟨congrArg View.core eq,Or.inl (congrArg View.owesD eq),Or.inl (congrArg View.exited eq),
    ⟨fun _ => c,fun _ => eq⟩⟩

def resultAt (t : Terms) (e : Evidence) (p : Rules) (day : Day) : Result :=
  ⟨t,day,params p day,e⟩

theorem phase_eq {t : Terms} {e : Evidence} {q : Moment}
    (w : Window t e q) (ok : e.error? t = none) (p : Rules) (day : Day) :
    (resultAt t e p day).phase =
      match e.pacts.head? with
      | none => .noAgreement
      | some a =>
        match a.route with
        | .originalAndIncoming => Transfer.ordinary t (params p day) e a
        | .creditorAndIncoming => if t.business then .acceptance (e.clauses a) else .outsideBusiness := by
  simp [resultAt,Result.phase,ok,Transfer.Premises.complete,params,
    Transfer.classify,w.started]
  rfl

theorem ordinary_phase {t : Terms} {e : Evidence} {q : Moment}
    (w : Window t e q) (ok : e.error? t = none) (p : Rules) (day : Day)
    {a : Pact} (single : e.pacts = [a]) (rte : a.route = .originalAndIncoming)
    (prior : ∀ m ∈ e.consents, m.precedes a.src = true ∧ p.contractualConsent = true) :
    (resultAt t e p day).phase = match e.consents.head? with
      | none => .noConsent
      | some _ => if (e.sentTo t.creditor).isEmpty then .waitingDispatch
        else if (letter t e).isSome then .replacement else .waitingReceipt := by
  rw [phase_eq w ok]
  have same := (letter_sync w (links _ _ ok) single).2.1
  have rel : (e.delivery a t.creditor).isEmpty = !(letter t e).isSome := by
    cases x : e.delivery a t.creditor <;> cases y : letter t e <;>
      simp [List.isEmpty,x,y] at same ⊢
  rcases one _ (links _ _ ok).oneC with no | ⟨m,yes⟩
  · simp [single,rte,Transfer.ordinary,no,List.isEmpty]
  obtain ⟨before,binds⟩ := prior m (by rw [yes]; exact .head ..)
  cases l : letter t e <;> simp [single,rte,Transfer.ordinary,yes,show [m].isEmpty = false from rfl,
    Evidence.prior,before,params,binds,rel,l]

private theorem plain_view {t : Terms} {e : Evidence} {q : Moment}
    (w : Window t e q) (ok : e.error? t = none) (p : Rules) (day : Day)
    (no : e.pacts = []) :
    oldView (encode t e q) e {finding := .notAgreed} = zView (resultAt t e p day) := by
  have ph : (resultAt t e p day).phase = .noAgreement := by rw [phase_eq w ok,no]; rfl
  simp only [zView,Result.activation?,Result.active,Result.incoming,Result.original,
    Result.exited,Result.mode?,ph]
  simp [Result.parties?,resultAt,no,encode]
  <;> rfl

set_option maxHeartbeats 600000 in
private theorem ordinary_view {t : Terms} {e : Evidence} {q : Moment}
    (w : Window t e q) (ok : e.error? t = none) (p : Rules) (day : Day)
    {a : Pact} (single : e.pacts = [a]) (rte : a.route = .originalAndIncoming)
    (prior : ∀ m ∈ e.consents, m.precedes a.src = true ∧ p.contractualConsent = true) :
    oldView (encode t e q) e (ordinaryDecision (stamp a.src) e.consents.head? (letter t e)) =
      zView (resultAt t e p day) := by
  have ph := ordinary_phase w ok p day single rte prior
  obtain ⟨_,pair,emptySent⟩ := letter_sync w (links _ _ ok) single
  have pre : (resultAt t e p day).evidence.pacts.head? = some a := by
    change e.pacts.head? = some a; rw [single]; rfl
  have ag : (resultAt t e p day).parties? = some ⟨t.original,t.incoming⟩ := by
    simp [Result.parties?,pre,Transfer.Pact.parties,rte,resultAt,single]
  have enc : encode t e q = ordinary t a.src.id (stamp a.src) q e.consents.head? (letter t e) := by
    simp [encode,single,rte]
  have act : (do let a' ← (resultAt t e p day).evidence.pacts.head?
                 let x ← ((resultAt t e p day).evidence.delivery a'
                    (resultAt t e p day).terms.creditor).head?
                 return x.src : Option Transfer.Mark).map stamp = (letter t e).map Prod.snd := by
    rw [pre, pair]
    change (do let a' ← some a
               let x ← (e.delivery a' t.creditor).head?
               return x.src : Option Transfer.Mark).map stamp = _
    simp [bind,Option.bind,pure]
    <;> cases (e.delivery a t.creditor).head? <;> rfl
  rw [enc]
  simp only [zView,Result.activation?,Result.active,Result.incoming,Result.original,
    Result.exited,Result.mode?,ph,ag,pre]
  cases e.consents.head? with
  | none => rfl
  | some m =>
    cases s : (e.sentTo t.creditor).isEmpty with
    | true =>
      rw [emptySent s]
      simp only [ordinaryDecision,oldView,basisOld,ordinary,agreement,reference,s]
      <;> rfl
    | false =>
      cases l : letter t e with
      | none =>
        simp only [ordinaryDecision,oldView,basisOld,ordinary,agreement,reference,s]
        <;> rfl
      | some z =>
        rw [l,pre] at act
        simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte,act]
        <;> rfl


def assumed (s o v : Bool) : Transfer.Mode :=
  if s then .subsidiary else if o && !v then .released else .solidary

def memberD : Transfer.Mode → Option Bool
  | .released => some false
  | .releaseOpen | .priorityOpen | .printedVsRelease => none
  | _ => some true

def acceptedView (t : Terms) (a : Pact) (v : Bool) (m : Transfer.Mode) : View :=
  ⟨⟨t.debt,t.creditor,t.original,t.incoming,some a.src.id,some [t.creditor,t.incoming],
      some (stamp a.src),some (stamp a.src),.inr (.acceptance ⟨a.subsidiary,a.offered,v⟩),
      some true,some true⟩, memberD m,(memberD m).map (!·),some m⟩

theorem modes (p : Rules) (day : Day) (s o v : Bool)
    (single : ¬ (s = true ∧ o = true)) (can : v = true → o = true) :
    let m := assumed s o v
    let n := Transfer.resolve (params p day) ⟨s,o,v⟩
    (memberD m = memberD n ∨ memberD n = none) ∧
    (m = n ↔ Reading p s o v) := by
  cases s <;> cases o <;> cases v <;> simp at single can
  all_goals
    cases w : p.wording <;> cases b : p.afterRefusal <;> cases u : p.release <;>
      simp [assumed,memberD,Transfer.resolve,Transfer.Clauses.effective,
        Transfer.Clauses.blocked,params,w,b,u,Reading]

private theorem special_view {t : Terms} {e : Evidence} {q : Moment}
    (w : Window t e q) (ok : e.error? t = none) (p : Rules) (day : Day)
    {a : Pact} (single : e.pacts = [a]) (rte : a.route = .creditorAndIncoming)
    (oneClause : ¬ (a.subsidiary = true ∧ a.offered = true)) :
    Compared (oldView (encode t e q) e
      (specialDecision t.business (clause a.subsidiary a.offered) (stamp a.src) (objection e).isSome))
      (zView (resultAt t e p day)) (Aligned t p e) := by
  obtain ⟨_,flag,offer⟩ := decline_sync w (links _ _ ok) single
  have ph : (resultAt t e p day).phase =
      if t.business then .acceptance ⟨a.subsidiary,a.offered,(objection e).isSome⟩ else .outsideBusiness := by
    rw [phase_eq w ok]
    simp [single,rte,Evidence.clauses,flag]
  have pre : (resultAt t e p day).evidence.pacts.head? = some a := by
    change e.pacts.head? = some a; rw [single]; rfl
  have ag : (resultAt t e p day).parties? = some ⟨t.creditor,t.incoming⟩ := by
    simp [Result.parties?,pre,Transfer.Pact.parties,rte,resultAt,single]
  have enc : encode t e q = special t a.src.id (clause a.subsidiary a.offered) (stamp a.src) q
      (objection e) := by simp [encode,single,rte]
  rw [enc]
  cases business : t.business with
  | false =>
    apply compared_eq
    · simp only [zView,Result.activation?,Result.active,Result.incoming,Result.original,
        Result.exited,Result.mode?,ph,ag,pre,business]
      rfl
    · simp [Aligned,business]
  | true =>
    let v := (objection e).isSome
    let m := assumed a.subsidiary a.offered v
    let n := Transfer.resolve (params p day) ⟨a.subsidiary,a.offered,v⟩
    have old : oldView
        (special t a.src.id (clause a.subsidiary a.offered) (stamp a.src) q (objection e)) e
        (specialDecision true (clause a.subsidiary a.offered) (stamp a.src) v) =
        acceptedView t a v m := by
      dsimp only [m,v,acceptedView]
      cases sub : a.subsidiary <;> cases off : a.offered <;> cases veto : (objection e).isSome <;>
        simp [sub,off,veto] at oneClause offer <;> rfl
    have new : zView (resultAt t e p day) = acceptedView t a v n := by
      simp only [zView,Result.activation?,Result.active,Result.incoming,Result.original,
        Result.exited,Result.mode?,ph,ag,pre,business,↓reduceIte]
      rfl
    have rule : Aligned t p e ↔ Reading p a.subsidiary a.offered v := by
      simp [Aligned,single,rte,business,v]
    rw [old,new]
    obtain ⟨part,iff⟩ := modes p day a.subsidiary a.offered v oneClause offer
    refine ⟨rfl,part,?_,?_⟩
    · rcases part with same | missing
      · exact Or.inl (congrArg (Option.map (!·)) same)
      exact Or.inr (congrArg (Option.map (!·)) missing)
    · rw [rule, ← iff]
      exact ⟨fun h => Option.some.inj (congrArg View.kind h),congrArg (acceptedView t a v)⟩


theorem compare_index {t : Terms} {e : Evidence} {q : Moment}
    (w : Window t e q) (ok : e.error? t = none) (p : Rules) (day : Day)
    (rep : Represented p e) :
    ∃ d, (encode t e q).run q = .ok d ∧
      Compared (oldView (encode t e q) e d) (zView (resultAt t e p day)) (Aligned t p e) := by
  have g := links t e ok
  rcases one _ g.oneA with no | ⟨a,yes⟩
  · refine ⟨{finding := .notAgreed},?_,compared_eq (plain_view w ok p day no) ?_⟩
    · rw [show encode t e q = empty t q by simp [encode,no]]
      exact none_decision t w.dist q q (before_self _)
    · simp [Aligned,no]
  have m : a ∈ e.pacts := by rw [yes]; exact .head ..
  have act := w.signed a m
  have r := rep a m
  cases route : a.route with
  | originalAndIncoming =>
    rw [route] at r
    have prior := r.2.2
    have times := (letter_sync w g yes).1
    refine ⟨_,?_,compared_eq (ordinary_view w ok p day yes route prior) ?_⟩
    · have enc : encode t e q = ordinary t a.src.id (stamp a.src) q e.consents.head? (letter t e) := by
        simp [encode,yes,route]
      rw [enc]
      exact ordinary_decision t w.dist _ _ q _ _ _ (before_self _) act
        (fun u hu => (stamp_order _ _).trans (prior u (hdMem hu)).1) times
    · simp [Aligned,yes,route]
  | creditorAndIncoming =>
    rw [route] at r
    refine ⟨_,?_,special_view w ok p day yes route r⟩
    have enc : encode t e q = special t a.src.id (clause a.subsidiary a.offered) (stamp a.src) q
        (objection e) := by simp [encode,yes,route]
    rw [enc]
    exact special_decision t w.dist _ _ (by unfold clause; split <;> simp; split <;> simp)
      _ _ _ _ (before_self _) act (decline_sync w g yes).1

end Compare.A
