import Dogma.DefenceAfterPaymentBridge




set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment.Trials
open Arrangement Arrangement.Source Portion
open Transfer.SuretyOutcome (Cover Joint)

def secured (n : Nat) : Cover :=
  ⟨{bank with totalPaymentLimit := some n},loan 7 100,⟨⟨1,0⟩,some 10,some 9⟩,
    .yes,.yes,.literal,[]⟩
def c := secured 40
def ref : Reference := ⟨loan 7 100,100,2,82⟩
def prior : Item Delivery := ⟨70,11,⟨1,0⟩,⟨7,0,1,.money 1,1⟩⟩
def cash (pos n : Nat) : Joint :=
  ⟨⟨0,0⟩,[prior],⟨85,11,⟨4,pos⟩,⟨7,2,1,.money 1,n⟩⟩,⟨5,1⟩,.yes,.yes⟩
def x : Filing :=
  ⟨⟨82,11,⟨2,0⟩,⟨1,2,100,7,.money 1,61⟩⟩,some ⟨83,11,⟨2,1⟩,⟨1,2,100,7,.money 1,61⟩⟩⟩
def collect (t : Moment) (n := 40) : Item Bond := ⟨86,11,t,{loan 7 n with creditor := 2}⟩
def r := collect ⟨5,0⟩
def first : Defect := ⟨31,⟨1,1⟩⟩
def plea (t : Moment) : Defect := ⟨45,t⟩
def late := plea ⟨4,1⟩
def early := plea ⟨3,1⟩
def facts (t : Moment) : Dates := ⟨ref,t,some t,none⟩
def old := facts ⟨1,1⟩
def fresh := facts ⟨4,1⟩
def separate := View.byDefect .each
def allIssues := View.byDefect .all

def history (d : Defect) (z : Dates) (pos := 0) (limit := 40) : History :=
  ⟨⟨⟨⟨loan 7 100,2,limit,⟨1,0⟩,.security false,true⟩,82,⟨2,0⟩,61,some (83,⟨2,1⟩)⟩,
      ⟨4,pos⟩,[],[],[first,d],[],[],[],false⟩,
    fun k => if k = 31 then old else z,fun _ => ref,fun _ => none,fun _ => none⟩
def quiet := history late fresh
def note (id : Key) (t : Moment) : Secondary.Warning.DeliveryRecord :=
  ⟨84,11,t,⟨2,0,id⟩⟩
def warned (h : History) (t : Moment := ⟨3,0⟩) : History :=
  {h with raw := {h.raw with letters := [note 82 t]}}
def joined (h : History) (t : Moment := ⟨3,0⟩) : History :=
  {h with raw := {h.raw with joined := [note 83 t]}}
def advice (h : History) (v := separate) (w := Basis.claim) (cover := c) (docs := x) :=
  (instruct cover ⟨0,0⟩ [prior] .yes h docs w v).map fun b =>
    (b.notified,b.instruction.mustTell.map Defect.id,b.instruction.notTold.map Defect.id,
     b.instruction.mustSend.map Paper.id,b.instruction.notSent.map Paper.id)
def pair (h : History) (d : Defect) (a := cash 0 41) (q := r) (v := separate)
    (w := Basis.claim) (cover := c) (docs := x) :=
  let test := decideCase cover a h docs w v q d
  (test .payment,test .collection)
def allowed := (some Outcome.mayRaise,some Outcome.mayRaise)
def splitResult := (some Outcome.outside,some Outcome.mayRaise)
def denied := (some Outcome.lost,some Outcome.lost)
def inactive := (some Outcome.inactive,some Outcome.inactive)
def invalid : Option Outcome × Option Outcome := (none,none)

def figures (n : Nat) :=
  (Portion.assess c (cash 0 n) (before c quiet) x .claim separate).map fun (y,p,e) =>
    (y.initial.inclusive,p.delivery.what.units,p.attributed,y.title.held,y.title.successor,e)

theorem amounts :
    figures 40 = some (⟨99,40,21⟩,40,40,59,r.what,0) ∧
    figures 41 = some (⟨99,40,21⟩,41,40,59,r.what,1) ∧
    pair quiet late (cash 0 40) = splitResult ∧ pair quiet late = splitResult ∧
    pair quiet late (cash 0 39) = invalid ∧ pair quiet late (cash 0 0) = invalid ∧
    pair quiet late (cash 0 41) (collect ⟨5,0⟩ 61) = invalid ∧
    pair quiet late (cash 0 41) (collect ⟨5,0⟩ 41) = invalid ∧
    pair quiet first = allowed := by
  repeat' first | apply And.intro | rfl


theorem witness :
    Frame c (cash 0 41) quiet x r late ∧ Omission.Absent quiet.raw ∧
    (∀ w v, pair quiet late (cash 0 41) r v w = splitResult ∧
      pair (joined quiet) late (cash 0 41) r v w = splitResult) := by
  have fork (h : History)
      (k : pair h late = splitResult) (w v) :
      pair h late (cash 0 41) r v w = splitResult := by
    have facts := (fork_iff ..).mp (And.intro (congrArg Prod.fst k) (congrArg Prod.snd k) :
      decideCase c (cash 0 41) h x .claim separate r late .payment = some .outside ∧
      decideCase c (cash 0 41) h x .claim separate r late .collection = some .mayRaise)
    obtain ⟨l,u⟩ := (fork_iff c _ h x w v r late).mpr facts
    simp [pair,l,u,splitResult]
  refine ⟨((decision_iff c (cash 0 41) quiet x .claim separate r late .collection .mayRaise).mp
    rfl).1,(Surplus.absent _).mpr ?_,fun w v => ⟨fork quiet rfl w v,fork (joined quiet) rfl w v⟩⟩
  rw [← Surplus.service]
  exact Bool.false_ne_true

def h60 := history late fresh 0 60
def r60 := collect ⟨5,0⟩ 60
def original (f : File) (d : Defect) :=
  contest (secured 60) (cash 0 61) f x .claim separate r60 d

theorem cutoff :
    original h60.raw late = none ∧ original {h60.raw with stop := r60.time} late = none ∧
    original h60.raw first = some true ∧
    (Portion.review (secured 60) (cash 0 61) h60.raw .claim separate).map Surplus.Review.title =
      some ⟨39,r60.what,(secured 60).terms,⟨4,0⟩⟩ ∧
    pair h60 late (cash 0 61) r60 separate .claim (secured 60) = splitResult ∧
    pair {h60 with raw := {h60.raw with stop := r60.time}} late
      (cash 0 61) r60 separate .claim (secured 60) = invalid := by
  repeat' first | apply And.intro | rfl

theorem notice :
    advice quiet = some (false,[],[],[],[]) ∧
    advice (warned quiet) = some (true,[31],[31],[],[]) ∧
    advice (warned quiet) separate .lawsuit = some (false,[],[],[],[]) ∧
    advice (joined quiet) separate .lawsuit = some (true,[31],[31],[],[]) ∧
    pair (warned quiet) first = denied ∧ pair (joined quiet) first = denied ∧
    pair (warned quiet) first (cash 0 41) r separate .lawsuit = allowed ∧
    pair (joined quiet) first (cash 0 41) r separate .lawsuit = denied ∧
    pair (warned quiet) late (cash 0 41) r allIssues = splitResult ∧
    pair (joined quiet) late (cash 0 41) r .byRequest = splitResult ∧
    pair (warned quiet ⟨4,0⟩) first = allowed ∧
    pair (joined quiet ⟨4,1⟩) first = allowed := by
  repeat' first | apply And.intro | rfl


def present := history early old
def learned := history early {old with learned := some ⟨4,1⟩}
def unborn := history early {old with arose := ⟨4,1⟩}
def deferred := history late old
def unknownToD := history early {old with learned := none}
def expires (t : Moment) := history early {old with expires := some t}
def byOrigin (h : History) (d : Defect) :=
  decideCase c (cash 0 41) h x .claim separate r d .origin
def usable (h : History) := canUse c (cash 0 41) h x .claim separate r early .collection

theorem clocks :
    advice (warned present) = some (true,[31,45],[31,45],[],[]) ∧
    advice (warned learned) = some (true,[31],[31],[],[]) ∧
    advice (warned unborn) = some (true,[31],[31],[],[]) ∧
    advice (warned deferred) = some (true,[31],[31],[],[]) ∧
    pair (warned present) early = denied ∧ pair (warned learned) early = allowed ∧
    pair (warned unborn) early = splitResult ∧ pair (warned deferred) late = splitResult ∧
    byOrigin unborn early = some .outside ∧ byOrigin deferred late = some .mayRaise ∧
    byOrigin quiet late = some .outside ∧
    pair (warned unknownToD) early = allowed ∧
    usable (warned unknownToD) = some false ∧ usable (warned learned) = some true ∧
    usable (warned present) = some false ∧
    advice (warned (expires ⟨4,1⟩)) = some (true,[31,45],[31,45],[],[]) ∧
    barred c (cash 0 41) (warned (expires ⟨4,1⟩)) x .claim separate r early = some true ∧
    pair (warned (expires ⟨4,1⟩)) early = inactive ∧
    pair (expires ⟨5,0⟩) early = inactive ∧ pair (expires ⟨5,1⟩) early = allowed ∧
    pair (expires ⟨3,1⟩) early = invalid := by
  repeat' first | apply And.intro | rfl

def day (p : Nat) (u := 4) := history (plea ⟨4,p⟩) old u
def sameDay (p : Nat) (u := 4) (n := 41) :=
  pair (day p u) (plea ⟨4,p⟩) (cash u n) (collect ⟨4,7⟩)
def sameNotice (p : Nat) :=
  pair (joined (day 3) ⟨4,p⟩) (plea ⟨4,3⟩) (cash 4 41) (collect ⟨4,7⟩)

theorem positions :
    sameDay 3 = allowed ∧ sameDay 4 = splitResult ∧ sameDay 5 = splitResult ∧
    sameDay 6 = splitResult ∧ sameDay 7 = inactive ∧ sameDay 8 = inactive ∧
    sameDay 5 4 40 = splitResult ∧ sameDay 5 6 40 = allowed ∧
    sameDay 5 6 41 = allowed ∧ sameNotice 3 = denied ∧
    sameNotice 4 = allowed ∧ sameNotice 5 = allowed ∧
    pair (day 3) (plea ⟨4,3⟩) (cash 4 41) (collect ⟨4,4⟩) = invalid ∧
    pair (day 5) (plea ⟨4,5⟩) (cash 4 41) (collect ⟨4,6⟩) = splitResult ∧
    pair (day 5) (plea ⟨4,5⟩) (cash 4 41) (collect ⟨5,2⟩) = invalid := by
  repeat' first | apply And.intro | rfl

def msg (id : Key) (t : Moment) : Sent := ⟨0,2,82,id,t⟩
def explain (h : History) (e : Sent) (d : Defect) (link := ref) : History :=
  {h with raw := {h.raw with told := [e]},statement := fun _ => some (link,d)}
def answer (t : Moment) := explain (warned quiet) (msg 31 t) first
def sheet : Paper := ⟨91,31,⟨3,1⟩,true,false⟩
def exhibit (p : Paper) (s : List Sent) (body : Paper) (link := ref) :=
  let h := answer ⟨3,1⟩
  {h with
    raw := {h.raw with proof := [p],sent := s},
    enclosure := fun _ => some (link,body)}
def correct := msg 91 ⟨3,3⟩
def sent (e : Sent) := exhibit sheet [e] sheet
def foreignDebt := {ref with debt := {ref.debt with source := 38}}
def wrong (p : Paper) := exhibit sheet [correct] p
def request : Paper := ⟨91,82,⟨3,1⟩,false,true⟩
def records (h : History) (v := separate) := pair h first (cash 0 41) r v

theorem paperTrail :
    advice (sent correct) = some (true,[31],[],[91],[]) ∧
    advice (wrong {sheet with reason := 45}) = some (true,[31],[],[91],[91]) ∧
    records (sent correct) = allowed ∧ records (exhibit sheet [] sheet) = denied ∧
    records (wrong {sheet with id := 92}) = denied ∧
    records (wrong {sheet with reason := 45}) = denied ∧
    records (wrong {sheet with available := ⟨3,2⟩}) = denied ∧
    records (wrong {sheet with forDefence := false}) = denied ∧
    records (exhibit sheet [correct] sheet foreignDebt) = denied ∧
    records (sent {correct with sender := 1}) = denied ∧
    records (sent {correct with target := 1}) = denied ∧
    records (sent {correct with matter := 84}) = denied ∧
    records (sent {correct with matter := 83}) = allowed ∧
    records (sent (msg 91 ⟨3,0⟩)) = denied ∧
    records (sent (msg 91 ⟨4,0⟩)) = denied ∧
    records (sent (msg 91 ⟨4,1⟩)) = denied ∧
    records (exhibit request [] request) = allowed ∧
    records (exhibit request [] request) .byRequest = denied ∧
    records (exhibit sheet [] sheet) .byRequest = allowed ∧
    records (exhibit {sheet with available := ⟨4,1⟩} [] sheet) = allowed := by
  repeat' first | apply And.intro | rfl

def partialAnswer := explain (warned present) (msg 31 ⟨3,2⟩) first
def justLearnt (t : Moment) :=
  explain (warned (history early {old with learned := some ⟨3,3⟩})) (msg 45 t) early

theorem responses :
    records (answer ⟨3,3⟩) = allowed ∧ records (answer ⟨4,0⟩) = denied ∧
    records (answer ⟨4,1⟩) = denied ∧
    records (explain (warned quiet) (msg 31 ⟨3,2⟩) first foreignDebt) = denied ∧
    records (explain (warned quiet) (msg 31 ⟨3,2⟩) {first with available := ⟨1,2⟩}) = denied ∧
    records (explain (warned quiet) {msg 31 ⟨3,2⟩ with target := 1} first) = denied ∧
    pair (justLearnt ⟨3,2⟩) early = denied ∧ pair (justLearnt ⟨3,3⟩) early = allowed ∧
    records partialAnswer = allowed ∧ records partialAnswer allIssues = denied ∧
    pair partialAnswer early = denied ∧
    pair (warned learned) early (cash 0 41) r allIssues = allowed := by
  repeat' first | apply And.intro | rfl

def only (ds : List Nat) := {c with i := {c.i with activeOn := fun n => decide (n ∈ ds)}}
def checkCover (k : Cover) := pair quiet late (cash 0 41) r separate .claim k
def checkBond (b : Bond) := pair quiet late (cash 0 41) {r with what := b}
def checkCall (b : Promise.Suit) :=
  pair quiet late (cash 0 41) r separate .claim c {x with call := {x.call with what := b}}
def checkPaid (p : Delivery) :=
  pair quiet late {cash 0 41 with actual := {(cash 0 41).actual with what := p}}
def paid := (cash 0 41).actual.what

theorem identities :
    checkCall x.call.what = splitResult ∧
    checkCall {x.call.what with principal := 8} = invalid ∧
    checkCall {x.call.what with k := 3} = invalid ∧
    checkCall {x.call.what with p := 3} = invalid ∧
    checkCall {x.call.what with qty := 40} = invalid ∧
    checkPaid paid = splitResult ∧ checkPaid {paid with giver := 0} = invalid ∧
    checkPaid {paid with recipient := 2} = invalid ∧
    checkPaid {paid with forKey := 8} = invalid ∧
    checkBond {r.what with debtor := 3} = invalid ∧
    checkBond {r.what with creditor := 1} = invalid ∧
    checkBond {r.what with key := 8} = invalid ∧
    checkBond {r.what with source := 28} = invalid ∧
    checkBond {r.what with object := .money 2} = invalid ∧
    pair quiet late (cash 0 41) {r with deal := 12} = invalid ∧
    pair quiet late (cash 0 41) {r with uid := 85} = invalid ∧
    pair quiet late (cash 0 41) {r with uid := 70} = invalid ∧
    pair quiet late (cash 0 41) {r with uid := 82} = invalid := by
  repeat' first | apply And.intro | rfl

theorem differentDates :
    advice (warned quiet) separate .claim (only [2]) = some (true,[31],[31],[],[]) ∧
    advice (warned quiet) separate .claim (only [4,5]) = none ∧
    checkCover (only [2]) = invalid ∧ checkCover (only [4,5]) = invalid ∧
    checkCover (only [2,5]) = invalid ∧ checkCover (only [2,4]) = splitResult ∧
    pair quiet late {cash 0 41 with payable := .unknown} = invalid ∧
    pair quiet late {cash 0 41 with complete := .unknown} = invalid ∧
    pair {quiet with raw := {quiet.raw with agreement := true}} late = invalid ∧
    pair quiet late (cash 0 41) {r with time := ⟨5,1⟩} = splitResult := by
  repeat' first | apply And.intro | rfl

def spoof (k : Reference) := history late {fresh with ref := k}
def mistaken (e : Secondary.Warning.DeliveryRecord) :=
  {quiet with raw := {quiet.raw with letters := [e]}}
def badKey := {quiet with raw := {quiet.raw with issues := [early,late]}}
def badPaper := {sent correct with raw := {(sent correct).raw with proof := [sheet,request]}}
def paperFromElsewhere := {sent correct with owner := fun _ => foreignDebt}

theorem attacks :
    pair (spoof foreignDebt) late = invalid ∧
    pair (spoof {ref with surety := 3}) late = invalid ∧
    pair (spoof {ref with call := 83}) late = invalid ∧
    pair (spoof {ref with instrument := 101}) late = invalid ∧
    pair quiet early = invalid ∧ pair badKey late = invalid ∧ advice badKey = none ∧
    records badPaper = invalid ∧ records paperFromElsewhere = invalid ∧
    records (mistaken ⟨84,11,⟨3,0⟩,⟨1,0,82⟩⟩) = allowed ∧
    records (mistaken ⟨84,12,⟨3,0⟩,⟨2,0,82⟩⟩) = allowed ∧
    records (mistaken ⟨84,11,⟨3,0⟩,⟨2,1,82⟩⟩) = allowed ∧
    records (mistaken ⟨84,11,⟨3,0⟩,⟨2,0,81⟩⟩) = allowed ∧
    records (mistaken (note 83 ⟨3,0⟩)) = denied := by
  repeat' first | apply And.intro | rfl




theorem counterexamples :
    contest c (cash 0 41) (expires ⟨4,1⟩).raw x .claim separate r early = some true ∧
    pair (expires ⟨4,1⟩) early = inactive ∧
    contest c (cash 0 41) (warned learned).raw x .claim separate r early = some false ∧
    pair (warned learned) early = allowed ∧
    (warned learned).raw = (warned present).raw ∧ pair (warned present) early = denied ∧
    contest c (cash 0 41) quiet.raw x .claim separate r late = none ∧
    pair quiet late = splitResult := by
  repeat' first | apply And.intro | rfl

theorem overlap :
    Common c quiet ∧
    ∀ w v cut, decideCase c (cash 0 41) quiet x w v r first cut =
      (contest c (cash 0 41) quiet.raw x w v r first).map outcome := by
  have common : Common c quiet := by
    refine ⟨(registered_iff ..).mp rfl,?_,by simp [quiet,history],by simp [quiet,history]⟩
    rintro d ⟨m,u⟩
    change d ∈ [first,late] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨(alive_iff ..).mp rfl,(knew_iff ..).mp rfl⟩
    · exact (Bool.false_ne_true u).elim
  exact ⟨common, fun w v cut => AfterPayment.oldAnswer (d := first) (r := r) common
    ⟨by decide,rfl⟩ ((alive_iff ..).mp rfl) _ _ w v cut⟩

def summary (h : History) (d : Defect) :=
  (examine c (cash 0 41) h x .claim allIssues r d).map fun z =>
    (z.prior.notified,z.prior.instruction.mustTell.map Defect.id,
     z.knewBefore,z.liveBefore,z.knowsNow,z.liveNow,z.priorLoss,
     z.payment,z.collection,z.origin)

theorem singleHistory :
    summary quiet late =
      some (false,[],false,false,true,true,false,.outside,.mayRaise,.outside) ∧
    summary (joined quiet) late =
      some (true,[31],false,false,true,true,false,.outside,.mayRaise,.outside) ∧
    summary (joined quiet) first =
      some (true,[31],true,true,true,true,true,.lost,.lost,.lost) ∧
    summary (joined deferred) late =
      some (true,[31],true,false,true,true,false,.outside,.mayRaise,.mayRaise) ∧
    summary (joined learned) early =
      some (true,[31],false,true,true,true,false,.mayRaise,.mayRaise,.mayRaise) ∧
    summary (joined (expires ⟨4,1⟩)) early =
      some (true,[31,45],true,true,true,false,true,.inactive,.inactive,.inactive) ∧
    summary badKey late = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Alert.AfterPayment.Trials
