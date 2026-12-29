import Dogma.DeviationBasisApply

set_option autoImplicit false
namespace Dogma.Exchange.DeviationBasis.Tests

def full : Story := ⟨16,9,Batch.Trials.sale 4 10,[],Trials.cutoff,true⟩
def part : Story := ⟨16,14,Batch.Trials.pack,[Batch.Trials.piece],Batch.Trials.cut,true⟩
def harm12 := {Trials.loss with amount := 12}
def notice (r : Remedy) : Notice := ⟨Trials.chosen r,false,harm12⟩
def wide := uniform .both .binding
def narrow := uniform .refusal .binding
def flexible := uniform .both .waivable

def closedRows (p : Point) : Register :=
  [⟨p,.statute,1,.complete .second⟩,⟨p,.contract,2,.complete .second⟩,
   ⟨p,.statute,3,.complete .third⟩,⟨p,.contract,4,.complete .third⟩]

def term (h : Story) (s : Source) (c : Clause) (id := 5) : Row := ⟨h.point,s,id,.term c⟩
def dossier (h : Story) (rs : Register := []) (vs := [wide,narrow]) : File :=
  ⟨rs ++ closedRows h.point,vs.map (fun v => (h.point,v))⟩
def single (h : Story) (s : Source) (c : Clause) := dossier h [term h s c]



theorem b953Attachment :
    original full = Trials.ordinary ∧
    supplemental .refusal Trials.ordinary (Trials.chosen .suspend) Trials.cutoff false harm12 = 0 ∧
    supplemental .both Trials.ordinary (Trials.chosen .suspend) Trials.cutoff false harm12 = 12 ∧
    supplemental .refusal Trials.ordinary (Trials.chosen .abandon) Trials.cutoff false harm12 = 12 ∧
    supplemental .both Trials.ordinary (Trials.chosen .abandon) Trials.cutoff false harm12 = 12 ∧
    once .refusal Trials.ordinary (Trials.chosen .suspend) Trials.cutoff false harm12 = 12 ∧
    once .both Trials.ordinary (Trials.chosen .suspend) Trials.cutoff false harm12 = 12 ∧
    damages (dossier full) full narrow (notice .suspend) = some (12,false) ∧
    damages (dossier full) full wide (notice .suspend) = some (12,true) ∧
    damages (dossier full) full narrow (notice .abandon) = some (12,true) ∧
    damages (dossier full) full wide (notice .abandon) = some (12,true) ∧
    (evaluate (dossier full) full (.respond (notice .suspend))).map
      (fun z => z.2.outcome) =
      [.response (some .reserved) (some 12) (some true),
       .response (some .reserved) (some 12) (some false)] := by
  repeat' first | apply And.intro | rfl

def noLoss := single full .statute (.loss .exclude)
def pactLoss := single full .contract (.loss .exclude)
def connect := single full .contract (.loss (.attach .both))
def loseExit := single full .statute (.measure .abandon (.capAt 0))
def loseHold := single full .contract (.measure .suspend (.replace 0))

def reverseLink := single full .contract (.loss .suspensionOnly)

theorem specialReference :
    citedAmount noLoss full wide (notice .abandon) = some 0 ∧
    citedAmount pactLoss full wide (notice .suspend) = some 0 ∧
    citedAmount connect full narrow (notice .suspend) = some 12 ∧
    citedAmount reverseLink full wide (notice .abandon) = some 0 ∧
    citedAmount reverseLink full narrow (notice .suspend) = some 12 ∧
    citedAmount loseHold full wide (notice .suspend) = some 0 := by
  repeat' first | apply And.intro | rfl

theorem isolated :
    basis noLoss full.point wide loss = some (.statute .exclude) ∧
    basis pactLoss full.point wide loss = some (.contract .exclude) ∧
    reaction noLoss full wide (notice .abandon) = some .dissolved ∧
    reaction pactLoss full wide (notice .suspend) = some .reserved ∧
    damages noLoss full wide (notice .abandon) = some (12,false) ∧
    damages pactLoss full wide (notice .suspend) = some (12,false) ∧
    damages connect full narrow (notice .suspend) = some (12,true) ∧
    reaction loseExit full wide (notice .abandon) = some .unchanged ∧
    reaction loseExit full wide (notice .suspend) = some .reserved ∧
    damages loseExit full wide (notice .abandon) = some (12,false) ∧
    reaction loseHold full wide (notice .suspend) = some .unchanged ∧
    reaction loseHold full wide (notice .abandon) = some .dissolved ∧
    damages loseHold full wide (notice .suspend) = some (12,false) := by
  repeat' first | apply And.intro | rfl

def at3 : Moment := ⟨2,3⟩
def paid4 := Exchange.sent (Redress.ExchangeFile.duty Trials.ordinary harm12) 4 12 ⟨2,2⟩
def credited := {full with xs := [paid4], cut := at3}
def later := {notice .suspend with harm := {harm12 with received := 4,settledAt := ⟨2,2⟩}}
def wrong := {notice .abandon with choice :=
  ⟨.abandon,⟨9,7,Trials.cutoff,⟨1,2,8⟩⟩⟩}

theorem paymentAndNotice :
    damages (dossier credited) credited wide later = some (8,true) ∧
    damages (single credited .contract (.loss .exclude)) credited wide later = some (8,false) ∧
    debt credited (notice .suspend) = none ∧
    damages (dossier full) full wide {notice .abandon with harm :=
      {harm12 with generalTests := false}} = none ∧
    reaction (dossier full) full wide wrong = some .unchanged ∧
    damages (dossier full) full wide wrong = some (12,false) ∧
    reaction (dossier full) full wide {notice .abandon with choice :=
      ⟨.abandon,⟨9,7,at3,⟨1,0,8⟩⟩⟩} = some .unchanged := by
  repeat' first | apply And.intro | rfl

def stop := Clause.second (.capAt 0) (.replace 35) .exclude
def liftBoth := Clause.third .lift .lift
def ask (h : Story) (n : Nat) (held : Option Batch.Hold := none) : Petition :=
  ⟨Batch.priceClaim h.order n,held⟩
def buyer (h : Story) (n : Nat) : Petition := ⟨Batch.goodsClaim h.order n,none⟩


theorem bothSources (s : Source) :
    position (single part s stop) part wide .abandon = some (.fixed 0) ∧
    position (single part s stop) part wide .suspend = some (.fixed 35) ∧
    damages (single full s stop) full wide (notice .abandon) = some (12,false) ∧
    basis (single part s stop) part.point wide (court .seller) = some .ordinary ∧
    hearing (single part s stop) part wide (ask part 41) = some .insufficient ∧
    hearing (single part s liftBoth) part wide (ask part 41) = some .pass ∧
    hearing (single part s liftBoth) part wide (buyer part 1) = some .pass ∧
    position (single part s liftBoth) part wide .abandon = some (.fixed 60) ∧
    position (single part s liftBoth) part wide .suspend = some (.fixed 60) ∧
    damages (single full s liftBoth) full wide (notice .suspend) = some (12,true) := by
  cases s <;> repeat' first | apply And.intro | rfl

def liftSeller := single part .contract (.court .seller .lift)
def maximum := term part .statute (.measure .suspend (.capAt 35))
def all := term part .contract (.measure .suspend (.replace 100))
def capSale := dossier part [maximum,all]
def privilege := dossier part [maximum,all,term part .contract (.court .seller .lift) 7]
def askHeld (n : Nat) (qty := 35) := ask part n (some (Batch.Trials.hold qty))

theorem partialDelivery :
    position (dossier part) part wide .abandon = some (.fixed 60) ∧
    position (dossier part) part wide .suspend = some (.fixed 60) ∧
    position (single part .contract (.measure .suspend (.replace 100))) part wide .suspend =
      some (.fixed 100) ∧
    position privilege part wide .suspend = some (.fixed 35) ∧
    position privilege part wide .abandon = some (.fixed 60) ∧
    hearing capSale part wide (askHeld 40) = some .pass ∧
    hearing capSale part wide (askHeld 41) = some .insufficient ∧
    hearing privilege part wide (askHeld 65) = some .pass ∧
    hearing privilege part wide (askHeld 66) = some .suspension ∧
    hearing privilege part wide (askHeld 40 36) = none ∧
    hearing liftSeller part wide (ask part 41) = some .pass ∧
    hearing liftSeller part wide (buyer part 1) = some .insufficient ∧
    hearing liftSeller part wide (ask part 101) = some .amount ∧
    hearing liftSeller part wide ⟨{Batch.priceClaim part.order 41 with against := 3},none⟩ =
      some .wrongParty := by
  repeat' first | apply And.intro | rfl

def waitAll := {part with order := Batch.Trials.allAtOnce}
def detached := {part with reciprocal := false}
def replaced := {part with order := Batch.Trials.optOut}

theorem boundaries :
    position (single waitAll .contract liftBoth) waitAll wide .suspend = some (.deferred 100) ∧
    hearing (single waitAll .contract liftBoth) waitAll wide (ask waitAll 1) = some .early ∧
    hearing (single detached .statute liftBoth) detached wide (ask detached 1) = none ∧
    position (single detached .statute stop) detached wide .suspend = none ∧
    position (dossier replaced) replaced wide .suspend = none := by
  repeat' first | apply And.intro | rfl

def onlyCourt : File :=
  ⟨[⟨part.point,.statute,1,.complete (.only (.court .seller))⟩,
    term part .contract (.court .seller .lift)],[(part.point,wide)]⟩

def pending : File := ⟨[⟨full.point,.contract,2,.complete .second⟩],[(full.point,wide)]⟩
def different (p : Point) : File :=
  ⟨⟨p,.statute,1,.complete .second⟩ :: pending.rows,[(p,wide)]⟩


theorem addresses :
    review pending full.point wide loss = ⟨.gap,.absent,none⟩ ∧
    review (dossier full) full.point wide loss = ⟨.absent,.absent,some .ordinary⟩ ∧
    (report pending full (.respond (notice .suspend)) wide).outcome =
      .response none (some 12) none ∧
    basis (different {full.point with version := 15}) full.point wide loss = none ∧
    basis (different {full.point with turn := 8}) full.point wide loss = none ∧
    basis (different {full.point with cut := at3}) full.point wide loss = none ∧
    basis (different {full.point with order := Batch.Trials.sale 4 10 .advance}) full.point wide loss = none ∧
    evaluate (different {full.point with turn := 8}) full (.respond (notice .abandon)) = [] ∧
    evaluate (dossier part) waitAll (.sue (ask waitAll 1)) = [] ∧
    evaluate (dossier part) {part with xs := []} (.sue (ask part 1)) = [] ∧
    hearing onlyCourt part wide (ask part 41) = some .pass ∧
    hearing onlyCourt part wide (askHeld 41) = none ∧
    hearing onlyCourt part wide (buyer part 1) = none ∧
    position onlyCourt part wide .suspend = none := by
  repeat' first | apply And.intro | rfl

def saysBoth := term full .statute (.loss (.attach .both))
def saysNeither := term full .statute stop 6
def contradictory := dossier full [saysBoth,saysNeither]

theorem collision :
    review contradictory full.point wide loss = ⟨.conflict,.absent,none⟩ ∧
    review (dossier full [saysNeither,saysBoth]) full.point wide loss =
      ⟨.conflict,.absent,none⟩ ∧
    review (dossier full [saysBoth,saysBoth]) full.point wide loss =
      ⟨.found (.attach .both),.absent,some (.statute (.attach .both))⟩ ∧
    damages contradictory full wide (notice .abandon) = none ∧
    reaction contradictory full wide (notice .abandon) = some .unchanged ∧
    basis contradictory full.point wide (court .buyer) = some .ordinary := by
  repeat' first | apply And.intro | rfl

def crossed (e : Evidence) :=
  dossier part [maximum,all,term part .statute (.court .seller .retain) 8,
    term part .contract (.court .seller .lift) 9] (alternatives .both e)

def observe (r : Report) :=
  (r.suspensionLimit,match r.outcome with | .trial _ a => a | _ => none)

def answers (d : File) (n : Nat) :=
  (evaluate d part (.sue (ask part n))).map fun z => observe z.2

theorem twoReadings :
    alternatives .both .unknown = [flexible,wide] ∧
    answers (crossed .yes) 41 = [(some (.fixed 35),some .insufficient)] ∧
    answers (crossed .no) 41 = [(some (.fixed 100),some .pass)] ∧
    answers (crossed .conflict) 41 = [] ∧
    answers (crossed .unknown) 41 =
      [(some (.fixed 100),some .pass),(some (.fixed 35),some .insufficient)] ∧
    basis (crossed .unknown) part.point wide (court .seller) =
      some (.joint .binding .retain .lift) ∧
    basis (crossed .unknown) part.point flexible (court .seller) =
      some (.joint .waivable .retain .lift) ∧
    answers (crossed .unknown) 40 =
      [(some (.fixed 100),some .pass),(some (.fixed 35),some .pass)] := by
  repeat' first | apply And.intro | rfl

def mixed := {wide with seller := .waivable}




theorem noSplice :
    (some (.fixed 35),some .pass) ∉ answers (crossed .unknown) 41 ∧
    (some (.fixed 100),some .insufficient) ∉ answers (crossed .unknown) 41 ∧
    answers {(crossed .unknown) with versions := [(part.point,mixed)]} 41 =
      [(some (.fixed 35),some .pass)] := by
  have w := twoReadings.2.2.2.2.1
  rw [w]
  refine ⟨by decide,by decide,rfl⟩


def competing := dossier full
  [saysBoth,term full .contract (.loss .exclude)] (alternatives .both .unknown)

theorem sameTwelve :
    (evaluate competing full (.respond (notice .suspend))).map (fun x => x.2.outcome) =
      [.response (some .reserved) (some 12) (some false),
       .response (some .reserved) (some 12) (some true)] ∧
    (evaluate competing full (.respond (notice .abandon))).map (fun x => x.2.outcome) =
      [.response (some .dissolved) (some 12) (some false),
       .response (some .dissolved) (some 12) (some true)] := by
  exact ⟨rfl,rfl⟩

def cured : Story :=
  {full with cut := at3,xs := [sent (goods 4) 4 23 at3]}

def saleAndLoss (h : Story) :=
  let d := dossier h [term h .contract liftBoth] [wide]
  (together d h (Trials.chosen .suspend).declaration harm12 40).map fun z =>
    (z.2.1.outcome,(observe z.2.2).2)



theorem singleNotice :
    saleAndLoss {cured with xs := []} =
      [(.response (some .reserved) (some 12) (some true),some .suspension)] ∧
    saleAndLoss cured =
      [(.response (some .reserved) (some 12) (some true),some .pass)] := by
  exact ⟨rfl,rfl⟩

end Dogma.Exchange.DeviationBasis.Tests
