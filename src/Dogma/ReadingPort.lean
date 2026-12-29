import Dogma.ReadingReplay
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Repeat.Pathway.Cash.Replay
open Life Life.Ledger Mixed Revision Integrated Common

inductive Answer where
  | problem (which : Stop)
  | proposed (state : Book) (outcome : Except Failure Integrated.Report)

structure Attempt where
  facts : Facts
  rights : Rights
  answer : Answer

def onVersion (i : Integrated.Request) (rs : List Step) (v : Review) : Attempt :=
  ⟨v.facts,v.rights,match v.result with
    | .error f => .problem f
    | .ok z => .proposed z (replay i rs z.h.file.receipts)⟩

def run (i : Integrated.Request) (s : Supplement) (t : Moment) (q : Plan) (rs : List Step) :=
  (examine i s t q rs).map fun d => d.versions.map (onVersion i rs)

theorem onWorld (i rs) (vs : List Review) (w p z a) :
    ⟨w,p,.proposed z a⟩ ∈ vs.map (onVersion i rs) ↔
      ⟨w,p,.ok z⟩ ∈ vs ∧ replay i rs z.h.file.receipts=a := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨x,y,b⟩,e,h⟩
    cases b with
    | error => simp [onVersion] at h
    | ok r =>
      simp only [onVersion,Attempt.mk.injEq,Answer.proposed.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact ⟨e,rfl⟩
  rintro ⟨m,rfl⟩
  exact ⟨⟨w,p,.ok z⟩,m,rfl⟩

theorem port_iff (i s t q rs v w p z a) (ok : run i s t q rs=some v) :
    ⟨w,p,.proposed z (.ok a)⟩ ∈ v ↔
    ∃ b, start i s=some b ∧ (initial b).last.through t=true ∧
      Extends b.history.e.file w ∧ MayClaim q.notice w p ∧
      Fits b t q p (initial b) rs z ∧
      z.h.file.receipts=rows b rs ∧ Matches i rs z.h.file.receipts a := by
  obtain ⟨d,h,rfl⟩ := Option.map_eq_some.mp ok
  obtain ⟨_,src,date,_⟩ := (inspect_iff ..).mp h
  rw [onWorld,replay_iff]
  constructor
  · rintro ⟨ver,transfer⟩
    obtain ⟨f,g,m⟩ := (success_iff h ..).mp ver
    exact ⟨d.basis,src,date,f,g,m,(inBook h _ _ _ ver).1,transfer⟩
  rintro ⟨b,a,_,e,p,f,_,x⟩
  cases Option.some.inj (a.symm.trans src)
  exact ⟨(success_iff h ..).mpr ⟨e,p,f⟩,x⟩

theorem reason_iff (i s t q rs v w p z a) (ok : run i s t q rs=some v) :
    ⟨w,p,.proposed z (.error (.rejected a))⟩ ∈ v ↔
    (∃ d, examine i s t q rs=some d ∧ ⟨w,p,.ok z⟩ ∈ d.versions) ∧
    rs≠[] ∧ (∀ r ∈ rs, ∃ a, r.kind=.pay a) ∧
    (∀ x ∈ z.h.file.receipts, x.event.day≤i.input.story.raw.asOf) ∧
    Integrated.evaluate (appendOnly i z.h.file.receipts) strict=.error a := by
  obtain ⟨d,h,rfl⟩ := Option.map_eq_some.mp ok
  rw [onWorld]
  simp only [h,Option.some.injEq,exists_eq_left']
  apply and_congr_right
  intro _
  have cut : (z.h.file.receipts.all fun x => decide (x.event.day≤i.input.story.raw.asOf))=true ↔
      ∀ x ∈ z.h.file.receipts, x.event.day≤i.input.story.raw.asOf := by simp [List.all_eq_true]
  rw [←cut,←@and_assoc (rs≠[]) _ _,←allPaid]
  cases r : rs.isEmpty || !(rs.all cashOnly)
  · cases e : z.h.file.receipts.all fun x => decide (x.event.day≤i.input.story.raw.asOf) with
    | false => simp [replay,r,e]
    | true =>
      cases k : Integrated.evaluate (appendOnly i z.h.file.receipts) strict with
      | error g => simp [replay,r,e,k]
      | ok u =>
        simp [replay,r,e,k]
        split
        · split <;> simp
        · simp
  simp [replay,r]
end Dogma.Repeat.Pathway.Cash.Replay
