import Dogma.SavedByReceiptHistory



set_option autoImplicit false
namespace Dogma.Foreign.SavedByReceipt
open Actor LeasePeril

variable {xs : List Input} {v : View} {m : Move} {now : Moment} {z : Result}

theorem same_report (ok : run xs v m now = some z) :
    assess z.file v (accepted z.seen) (timely z.file v m z.seen) = z.report := by
  obtain ⟨_,_,_,b,k,hb,hk,h⟩ := (run_iff ..).mp ok
  rw [Bool.eq_iff_iff.mpr ((accepted_iff ..).trans hb.symm),
      Bool.eq_iff_iff.mpr ((timely_iff ..).trans hk.symm)]
  exact (assess_iff ..).mpr h


theorem one_file {w : View} {later : Moment} {y : Result}
    (h : run xs v m now = some z) (g : run xs w m later = some y) :
    z.file = y.file ∧ Matches m.address z.file := by
  have a := ((run_iff ..).mp h).1
  have b := ((run_iff ..).mp g).1
  exact ⟨Option.some.inj (((route_iff ..).mpr a).symm.trans ((route_iff ..).mpr b)),a.1⟩

def Payment (x : Input) (v : View) (m : Move) (now : Moment) : Prop :=
  Conditions x v ∧ m.causal = true ∧
  ∃ r, Directed x m now r ∧ r.what.act = .accept ∧ Before r.time (endpoint v.stop x.l)

theorem saved_iff (ok : run xs v m now = some z) :
    z.report.saved = true ↔ Payment z.file v m now := by
  obtain ⟨_,_,obs,b,k,hb,hk,h⟩ := (run_iff ..).mp ok
  rw [← (assess_iff ..).mpr h]
  change rescue z.file v b k = true ↔ _
  rw [rescue_iff]
  constructor
  · rintro ⟨facts,y,c⟩
    obtain ⟨r,rh,act⟩ := hb.mp y
    obtain ⟨cause,q,qh,t⟩ := hk.mp c
    have eq := Option.some.inj (qh.symm.trans rh)
    subst q
    exact ⟨facts,cause,r,(obs r).mp rh,act,t⟩
  · rintro ⟨facts,cause,r,rh,act,t⟩
    have seen := (obs r).mpr rh
    exact ⟨facts,hb.mpr ⟨r,seen,act⟩,hk.mpr ⟨cause,r,seen,t⟩⟩



theorem receipt_boundary (ok : run xs v m now = some z)
    (facts : Conditions z.file v) (r : Note) (seen : z.seen = some r)
    (act : r.what.act = .accept) :
    z.report.saved = true ↔ m.causal = true ∧ Before r.time (endpoint v.stop z.file.l) := by
  have obs := ((run_iff ..).mp ok).2.2.1
  rw [saved_iff ok]
  constructor
  · rintro ⟨_,c,q,d,_,t⟩
    have h := Option.some.inj (((obs q).mpr d).symm.trans seen)
    exact ⟨c,h ▸ t⟩
  · exact fun ⟨c,t⟩ => ⟨facts,c,r,(obs r).mp seen,act,t⟩



theorem realized_iff (book view move cut x) :
    (∃ y, run book view move cut = some y ∧ y.file = x ∧ y.report.saved = true) ↔
    Unique book move.address x ∧ Admissible x move cut ∧ Payment x view move cut := by
  constructor
  · rintro ⟨y,ok,rfl,h⟩
    have g := (run_iff ..).mp ok
    exact ⟨g.1,g.2.1,(saved_iff ok).mp h⟩
  · rintro ⟨u,a,h⟩
    let o := observe x move cut
    let y := Result.mk x o (assess x view (accepted o) (timely x view move o))
    have ok : run book view move cut = some y := by
      simp [run,(route_iff ..).mpr u,(ready_iff ..).mpr a,y,o]
    exact ⟨y,ok,rfl,(saved_iff ok).mpr h⟩

theorem difference_iff (ok : run xs v m now = some z) :
    z.report.saved ≠ z.report.original.saved ↔
      Payment z.file v m now ∧ z.file.tender.selectPerson ≠ [] := by
  rw [← saved_iff ok,← same_report ok]
  exact (gap_iff ..).trans (and_congr_left' (rescue_iff ..).symm)

theorem early_loss (ok : run xs v m now = some z) (early : v.stop = .rightArises) :
    z.report.saved = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have e := ((saved_iff ok).mp h).1.1.2.2.1.1
  exact EndPoint.noConfusion (early.symm.trans e)



theorem before_reply (ok : run xs v m now = some z) (r : Note)
    (q : m.reply = some r) (f : Before now r.time) :
    z.seen = none ∧ z.report.received = false ∧ z.report.saved = false ∧
    z.report.account.openAmount = z.file.r.principal.units := by
  have n : z.seen = none := by
    cases e : z.seen with
    | none => rfl
    | some y =>
      have d := ((run_iff ..).mp ok).2.2.1 y |>.mp e
      have eq := Option.some.inj (d.1.symm.trans q)
      have le := d.2.1
      rw [eq] at le
      simp only [Before,By] at le f
      omega
  have no : z.report.saved = false := by
    apply Bool.eq_false_iff.mpr
    intro s
    obtain ⟨_,_,y,d,_⟩ := (saved_iff ok).mp s
    have p := (((run_iff ..).mp ok).2.2.1 y).mpr d
    rw [n] at p
    contradiction
  refine ⟨n,?_,no,?_⟩ <;> rw [← same_report ok,n] <;>
    simp [assess,residual,taken,accepted,choice,settle,proposal,single,Input.r]




def Result.position (y : Result) : Option PersonalOffer.Result :=
  if y.report.canAccept then
    some ⟨choice y.seen, (choice y.seen).map (fun a =>
      match a with
      | .accept => y.report.canAccept
      | .decline => y.report.canDecline),
      Verification.stillOwed y.file.r.principal y.report.account⟩
  else none

theorem same_choice (x m t) :
    PersonalOffer.single (PersonalOffer.given x.tender t (history m)) =
      some (choice (observe x m t)) := by
  unfold observe PersonalOffer.given history
  cases m.reply with
  | none => rfl
  | some y =>
    cases s : y.time.through t <;> cases b : PersonalOffer.related x.tender y <;>
      simp [List.filter,s,b,PersonalOffer.single,choice]

theorem judge_eq (ok : run xs v m now = some z) :
    z.position = PersonalOffer.judge v.text (proposal z.file v) now (history m) := by
  have g := (run_iff ..).mp ok
  have p : observe z.file m now = z.seen := by
    cases e : observe z.file m now with
    | some r => exact ((g.2.2.1 r).mpr ((observe_iff ..).mp e)).symm
    | none =>
      cases d : z.seen with
      | none => rfl
      | some r => exact e.symm.trans ((observe_iff ..).mpr ((g.2.2.1 r).mp d))
  have av : PersonalOffer.available (proposal z.file v) now (history m) = true :=
    g.2.1.2.2.2.2
  have j : PersonalOffer.single (PersonalOffer.given (proposal z.file v) now (history m)) =
      some (choice z.seen) := by rw [← p]; exact same_choice ..
  have yes (t : Tender) : allowed v.text t .accept = PersonalOffer.scope v.text t :=
    Bool.eq_iff_iff.mpr ((accept_iff ..).trans (PersonalOffer.scope_iff ..).symm)
  simp only [Result.position,← same_report ok,assess,PersonalOffer.judge,av,Bool.and_true,j,
    Option.map_some,← yes,PersonalOffer.result,accepted]
  cases choice z.seen with
  | none => rfl
  | some a => cases a <;> rfl

theorem position_iff (ok : run xs v m now = some z) (a : PersonalOffer.Result) :
    z.position = some a ↔ PersonalOffer.Established v.text (proposal z.file v) ∧
      PersonalOffer.result v.text (proposal z.file v) (choice z.seen) = a := by
  unfold Result.position
  rw [← same_report ok]
  simp only [assess]
  have y := accept_iff v.text (proposal z.file v)
  rw [← y]
  split
  · next h =>
    rw [Option.some.injEq,and_iff_right h]
    unfold PersonalOffer.result accepted
    cases choice z.seen with
    | none => rfl
    | some c => cases c <;> rfl
  · next h => simp [h]



theorem remaining (ok : run xs v m now = some z) (a : PersonalOffer.Result)
    (out : z.position = some a) (d : Demand) :
    a.due = some d ↔ 0 < z.report.account.openAmount ∧
      d = ⟨z.file.r.principal.creditor,z.file.r.principal.debtor,
        z.file.r.principal.conduct,z.file.r.principal.object,z.report.account.openAmount⟩ ∧
      d.against ≠ z.file.r.proposal.what.giver := by
  have payer : z.file.r.proposal.what.giver ≠ z.file.r.principal.debtor :=
    ((position_iff ok a).mp out).1.2.2.1.1
  unfold Result.position at out
  split at out
  · cases Option.some.inj out
    rw [Verification.remains]
    exact ⟨fun ⟨n,e⟩ => ⟨n,e,by rw [e]; exact Ne.symm payer⟩,fun h => ⟨h.1,h.2.1⟩⟩
  · contradiction




theorem refusal_iff (ok : run xs v m now = some z) (lawful : Bool) :
    z.position = some ⟨some .decline,some lawful,some z.file.r.principal.answer⟩ ↔
    PersonalOffer.Established v.text (proposal z.file v) ∧
    (∃ r, Directed z.file m now r ∧ r.what.act = .decline) ∧
    (lawful = true ↔ z.file.tender.selectPerson ≠ []) := by
  have obs := ((run_iff ..).mp ok).2.2.1
  have declined : choice z.seen = some .decline ↔
      ∃ r, Directed z.file m now r ∧ r.what.act = .decline := by
    simp only [← obs]
    cases z.seen <;> simp [choice]
  rw [position_iff ok,← declined]
  constructor
  · rintro ⟨h,e⟩
    have c := congrArg PersonalOffer.Result.seen e
    change choice z.seen = some .decline at c
    have a := congrArg PersonalOffer.Result.authorized e
    rw [PersonalOffer.result,c] at a
    have r : allowed v.text (proposal z.file v) .decline = lawful := Option.some.inj a
    rw [← r]
    exact ⟨h,c,(refusal_boundary _ _ h).2.1⟩
  · rintro ⟨h,c,p⟩
    have o : z.position = some (PersonalOffer.result v.text (proposal z.file v)
          (some .decline)) := (position_iff ok _).mpr ⟨h,by rw [c]⟩
    rw [judge_eq ok] at o
    have due := (PersonalOffer.refusal _ _ _ _ _ o rfl).1
    change _ = some z.file.r.principal.answer at due
    have auth : allowed v.text (proposal z.file v) .decline = lawful :=
      Bool.eq_iff_iff.mpr ((refusal_boundary _ _ h).2.1.trans p.symm)
    refine ⟨h,?_⟩
    rw [c,← auth,← due]
    rfl

theorem full_discharge (ok : run xs v m now = some z) (h : z.report.saved = true) :
    z.position = some ⟨some .accept,some true,none⟩ ∧
    z.report.account = ⟨z.file.r.principal.units,0,0⟩ ∧
    z.report.canOffer = true ∧ z.report.effective = true ∧
    (z.report.original.duty = true ↔ z.file.tender.selectPerson = []) ∧
    (z.report.canDecline = true ↔ z.file.tender.selectPerson ≠ []) := by
  obtain ⟨⟨_,_,_,_,_,_,_,full⟩,_,r,d,a,_⟩ := (saved_iff ok).mp h
  have o := (((run_iff ..).mp ok).2.2.1 r).mpr d
  have c : choice z.seen = some .accept := by simp [choice,o,a]
  rw [← same_report ok] at h ⊢
  change rescue z.file v (accepted z.seen) (timely z.file v m z.seen) = true at h
  obtain ⟨_,_,p,u,w,_⟩ := consequences _ _ _ _ h
  have ef := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
  have scope := ((valid_iff ..).mp ef).1
  have t := ((Bool.and_eq_true _ _).mp ef).1
  have sum : (proposal z.file v).frame.proposal.what.units = z.file.r.principal.units :=
    full
  have bal : residual (proposal z.file v) (accepted z.seen) =
      ⟨z.file.r.principal.units,0,0⟩ := by
    rw [residual,t,if_pos rfl,sum]
    change settle z.file.r.principal.units z.file.r.principal.units = _
    simp [settle]
  refine ⟨?_,bal,p,ef,u,w⟩
  have charge : z.position = some (PersonalOffer.result v.text (proposal z.file v)
      (some .accept)) := (position_iff ok _).mpr ⟨scope,by rw [c]⟩
  rw [judge_eq ok] at charge
  obtain ⟨zero,auth⟩ := PersonalOffer.allAccepted _ _ _ _ _ charge rfl sum
  rw [position_iff ok,c]
  exact ⟨scope,by rw [← zero,← auth]; rfl⟩

end Dogma.Foreign.SavedByReceipt
