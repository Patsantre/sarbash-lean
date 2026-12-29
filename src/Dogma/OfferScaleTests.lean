import Dogma.OfferScaleBridge
import Dogma.PartRefusal



set_option autoImplicit false

namespace Dogma.OfferScale.Trial
open Redress.Cooperate

def debt : Bond := ⟨71,13,1,.agreement,1,2,.doAct,.thing 41,10⟩
def offer (who units : Nat) : Quality.Event :=
  ⟨⟨32,13,⟨5,1⟩,⟨71,1,who,.thing 41,units⟩⟩,6,false⟩
def sample (v : Nat) : Quality.Sample.Proof :=
  ⟨33,13,⟨5,2⟩,⟨32,71,.thing 41,v⟩⟩
def previous (n : Nat) : Item Delivery := ⟨31,13,⟨4,1⟩,⟨71,1,2,.thing 41,n⟩⟩
def possible : Quality.Sample.Result := ⟨{offer 2 10 with received := true},8⟩
def direct : Input := {
  debt, places := [⟨.term,6⟩], dueDay := 5, paid := [], offer := offer 2 10
  mandates := [], minimum := 8, sample := sample 8, options := [possible]
  reply := ⟨34,13,⟨5,4⟩,⟨71,32,2,1,true⟩⟩, ready := true, cut := ⟨5,6⟩, cured := none }
def mandate (c : Recipient.Capacity) : Recipient.Mandate := ⟨3,2,71,13,c⟩
def represented (v : Nat) (stop : Moment) :=
  {direct with
    offer := offer 3 10, sample := sample v,
    mandates := [mandate (.period ⟨4,0⟩ stop)]}
def good := represented 8 ⟨6,0⟩
def poor := represented 7 ⟨6,0⟩
def expired := represented 8 ⟨5,0⟩

def original (x : Input) : Portion.Tender :=
  ⟨x.debt,x.places,x.paid,x.offer,x.offer.act.time.day == x.dueDay,
    x.reply.time,x.cut,x.cured,x.ready,true,
    {separable := true, together := false, inconvenience := true, provisions := []}⟩
def oldCase (x : Input) := {scene x with noOtherWay := true}


theorem d2448_sample :
    let low := {direct with sample := sample 7}
    Quality.Sample.Linked low.offer low.reply.time low.sample ∧
    quality (standard low) 8 low.options low.offer ⟨5,1⟩ low.sample = .unknown ∧
    (run low).quality = .no ∧ (run direct).quality = .yes ∧
    Portion.refusal (original low) = true ∧ ordinary true (oldCase low) = true ∧
    DefaultTime.creditorLate (oldCase low) = true ∧
    (run low).proper = .no ∧ (run low).late = .no ∧
    (run direct).proper = .yes ∧ (run direct).late = .yes := by
  refine ⟨(Quality.Sample.attached ..).mp (by rfl), ?_⟩
  repeat' first | apply And.intro | rfl



theorem d2459_recipient :
    Recipient.atSource .author (recipients good) good.offer.act = true ∧
    Recipient.atSource .author (recipients expired) expired.offer.act = false ∧
    (Recipient.towards (recipients expired) expired.offer.act).direct expired.offer.act = true ∧
    Portion.refusal (original good) = false ∧
    DefaultTime.creditorLate (oldCase good) = false ∧
    DefaultTime.creditorLate (oldCase expired) = false ∧
    (block good).creditor = 2 ∧ (block good).response = .refusal (offer 3 10) true ∧
    (run good).late = .yes ∧ (run expired).late = .no := by
  repeat' first | apply And.intro | rfl

def noRefusal := {good with reply :=
  {good.reply with what := {good.reply.what with refused := false}}}


theorem changes :
    poor = {good with sample := {good.sample with what := {good.sample.what with reading := 7}}} ∧
    expired = {good with mandates := [mandate (.period ⟨4,0⟩ ⟨5,0⟩)]} ∧
    path poor = (.no,true,.no,true,.no,10) ∧
    path good = (.yes,true,.yes,true,.yes,10) ∧
    path expired = (.yes,false,.no,true,.no,10) ∧
    path noRefusal = (.yes,true,.yes,false,.no,10) ∧
    path direct = (.yes,true,.yes,true,.yes,10) := by
  repeat' first | apply And.intro | rfl



theorem boundary (v : Nat) (stop : Moment) :
    (run (represented v stop)).late = .yes ↔
      8 ≤ v ∧ (Moment.mk 5 1).earlier stop = true := by
  let x := represented v stop
  have h : History x := (history_iff _).mp (by rfl)
  have w : Whole x := (whole_iff _).mp (by rfl)
  have l : Quality.Sample.Linked x.offer (asOf x) x.sample := (Quality.Sample.attached ..).mp (by rfl)
  have r : Refused x := (refusal_iff _).mp (by rfl)
  have a : Authorized x.debt x.mandates x.offer.act ↔ (Moment.mk 5 1).earlier stop = true := by
    have t := period_iff debt (offer 3 10).act ⟨4,0⟩ stop (by decide)
    exact t.trans (and_iff_right (by rfl))
  change (run x).late = .yes ↔ _
  rw [facts_iff, and_iff_right h, and_iff_right w, and_iff_right l, a, and_iff_right r,
    and_iff_left (show x.ready = true from rfl)]
  rfl

theorem realized : DelayByRefusal good ∧ ¬ DelayByRefusal poor ∧ ¬ DelayByRefusal expired := by
  rw [← late_iff, ← late_iff, ← late_iff]
  exact ⟨rfl, by decide, by decide⟩


def revoked := {good with mandates := [mandate (.revoked false false false)]}
theorem authority_limits :
    Recipient.atSource .author (recipients revoked) revoked.offer.act = true ∧
    path revoked = (.yes,false,.no,true,.no,10) ∧
    (run (represented 8 ⟨5,1⟩)).late = .no ∧
    (run (represented 8 ⟨5,2⟩)).late = .yes ∧
    (run (represented 9 ⟨6,0⟩)).late = .yes ∧
    (run {good with mandates := [⟨3,2,72,13,.valid⟩]}).authorized = false ∧
    (run {good with mandates := [⟨3,2,71,14,.valid⟩]}).authorized = false ∧
    (run {good with mandates := [⟨3,1,71,13,.valid⟩]}).authorized = false := by
  repeat' first | apply And.intro | rfl



theorem evidence_limits :
    path {good with sample := {good.sample with what := {good.sample.what with delivery := 31}}} =
      (.unknown,true,.unknown,true,.unknown,10) ∧
    path {good with sample := {good.sample with time := ⟨5,5⟩}} =
      (.unknown,true,.unknown,true,.unknown,10) ∧
    path {poor with options := []} = (.unknown,true,.unknown,true,.unknown,10) ∧
    path {good with options := []} = (.yes,true,.yes,true,.yes,10) ∧
    path {expired with sample := {good.sample with uid := 32}} =
      (.unknown,false,.no,true,.no,10) ∧
    (run {good with places := []}).late = .unknown ∧
    (run {good with places := [⟨.term,7⟩]}).late = .no ∧
    (run {good with dueDay := 6}).late = .no := by
  repeat' first | apply And.intro | rfl

theorem reply_limits :
    path {good with ready := false} = (.yes,true,.yes,true,.no,10) ∧
    path {good with reply := {good.reply with what := {good.reply.what with delivery := 31}}} =
      (.yes,true,.yes,false,.no,10) ∧
    (run {good with reply := {good.reply with what := {good.reply.what with creditor := 3}}}).late = .no ∧
    (run {good with reply := {good.reply with uid := 33}}).late = .no ∧
    (run {good with offer := {good.offer with received := true}}).late = .no ∧
    (run {good with cut := ⟨5,3⟩}).late = .no ∧
    (run {good with cut := ⟨5,4⟩}).late = .yes ∧
    (run {good with cured := some ⟨5,6⟩}).late = .no ∧
    (run {good with cured := some ⟨5,7⟩}).late = .yes := by
  repeat' first | apply And.intro | rfl

def four (priorUnits : Nat) :=
  {good with paid := [previous priorUnits], offer := offer 3 4}

theorem amounts :
    (run {good with offer := offer 3 9}).late = .no ∧
    (run {good with offer := offer 3 11}).late = .no ∧
    (run {good with offer := offer 3 0}).late = .no ∧
    (run {good with paid := [previous 1]}).late = .no ∧
    path (four 5) = (.yes,true,.no,true,.no,5) ∧
    path (four 6) = (.yes,true,.yes,true,.yes,4) ∧
    path (four 7) = (.yes,true,.no,true,.no,3) ∧
    (run {four 6 with paid := [{previous 6 with uid := 32}]}).late = .no ∧
    (run {four 6 with paid := [{previous 6 with uid := 33}]}).late = .no ∧
    (run {four 6 with paid := [{previous 6 with time := ⟨5,3⟩}]}).late = .no := by
  repeat' first | apply And.intro | rfl




theorem wrong_debt :
    path {good with debt := {debt with object := .thing 42}} =
      (.yes,true,.no,true,.no,10) ∧
    (run {good with debt := {debt with debtor := 4}}).proper = .no ∧
    (run {good with debt := {debt with deal := 14}}).late = .no ∧
    (run {good with debt := {debt with key := 72}}).late = .no ∧
    (run {good with reply := {good.reply with time := ⟨5,0⟩}}).refused = false := by
  repeat' first | apply And.intro | rfl




theorem counterexamples :
    (∃ x, DefaultTime.creditorLate (scene x) = true ∧ (run x).late = .no) ∧
    (∃ x, DefaultTime.creditorLate (scene x) = false ∧ (run x).late = .yes) :=
  ⟨⟨{direct with sample := sample 7},rfl,rfl⟩,⟨good,rfl,rfl⟩⟩

end Dogma.OfferScale.Trial
