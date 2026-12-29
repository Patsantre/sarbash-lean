import Dogma.BankStandstillLoss




set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Standstill.Consequence
open Inaction (Loss)
def tracked (x : Input) (e : Item Loss) :=
  Inaction.names x.file x.act x.cut e &&
  e.deal == x.act.doc && e.what.pause == x.act.id && e.what.asset == x.file.copy.sent.text.object &&
  e.uid != x.act.id && e.uid != x.act.claim && e.time.through x.cut &&
  x.file.start.through e.time && (Maturity.close x.file e.time).isSome &&
  decide (e.what.credit ≤ e.what.full) && (phase x e == Phase.during || regularEnd x)
def consequence (x : Input) (e : Item Loss) :=
  if tracked x e then
    (ruling x).map fun z => (phase x e,
      payLoss x.people z.1 e.what.byWhom e.what.causation e.what.full e.what.credit)
  else none
theorem inside (x e) : verified x e=true ↔ tracked x e=true ∧
    Maturity.live x.file e.time=true ∧
    ∃ z, Maturity.close x.file e.time=some z ∧ 0<z.onDemand := by
  rw [verified_iff]
  cases h : Maturity.close x.file e.time <;>
    simp [tracked,h,and_assoc,and_comm,and_left_comm]
theorem retained (x e a) (h : expense x e=some a) : consequence x e=some a := by
  cases g : verified x e
  · simp [expense,g] at h
  · simpa [consequence,(inside ..).mp g|>.1] using (show
      (ruling x).map (fun z => (phase x e,payLoss x.people z.1 e.what.byWhom
         e.what.causation e.what.full e.what.credit))=some a from by simpa [expense,g] using h)
theorem detail (x e v result) : consequence x e = some (v,result) ↔
    tracked x e = true ∧ phase x e = v ∧ ∃ s k, ruling x = some (s,k) ∧
      payLoss x.people s e.what.byWhom e.what.causation e.what.full e.what.credit = result := by
  cases h : ruling x with
  | none => simp [consequence,h]
  | some pair =>
    obtain ⟨s,k⟩ := pair
    cases a : tracked x e <;> simp [consequence,a,h]



theorem amount (x e v p n) : consequence x e = some (v,[1,p,n]) ↔
    tracked x e = true ∧ phase x e = v ∧
    (∃ ps, responsibility x = some ps ∧ p ∈ ps) ∧
    e.what.byWhom = p ∧ e.what.causation = some true ∧
    0 < e.what.full ∧ n + e.what.credit = e.what.full := by
  rw [detail,liable_iff]
  constructor
  · rintro ⟨ok,d,s,k,r,h⟩
    obtain ⟨who,pos,rfl,link,rfl,diff⟩ := (loss_iff ..).mp h
    have bound : e.what.credit≤e.what.full := by
      simp only [tracked,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ok.1.2
    exact ⟨ok,d,⟨who,k,r⟩,rfl,link,pos,by rw [←diff,Nat.sub_add_cancel bound]⟩
  · rintro ⟨ok,d,⟨who,k,r⟩,rfl,link,pos,total⟩
    exact ⟨ok,d,.no,k,r,(loss_iff ..).mpr ⟨who,pos,rfl,link,rfl,by rw [←total,Nat.add_sub_cancel]⟩⟩

def ledger (x : Input) (es : List (Item Loss)) : Option (List Line) :=
  if EventKeys.distinct (es.map Item.uid) && EventKeys.distinct (es.map (·.what.incident))
  then some (es.map fun e => (e.what.incident,consequence x e)) else none

theorem ledger_iff (x es rows) : ledger x es = some rows ↔
    EventKeys.Unique (es.map Item.uid) ∧ EventKeys.Unique (es.map (·.what.incident)) ∧
      es.map (fun e => (e.what.incident,consequence x e)) = rows := by
  unfold ledger
  split <;> simp_all [← EventKeys.distinct_iff,and_assoc]

theorem no_double {x es rows} (h : ledger x es = some rows) :
    EventKeys.Unique (rows.map Prod.fst) := by
  obtain ⟨_,u,rfl⟩ := (ledger_iff ..).mp h
  simpa only [List.map_map,Function.comp_def] using u

end Dogma.Guarantee.Pause.Standstill.Consequence
