import Dogma.DeviationBasisChoice




set_option autoImplicit false
namespace Dogma.Exchange.DeviationBasis
open Redress.ExchangeFile



structure Story where
  edition : Key
  turn : Key
  order : Batch.Order
  xs : Batch.Entries
  cut : Moment
  reciprocal : Bool
  deriving Repr, DecidableEq

def Story.point (h : Story) : Point :=
  ⟨h.edition,h.turn,h.order,Batch.seen h.xs h.cut,h.cut,h.reciprocal⟩

def Story.valid (h : Story) :=
  h.order.rules == {} && h.reciprocal && Batch.priced h.order

theorem valid_iff (h : Story) : h.valid = true ↔
    h.order.rules = {} ∧ h.reciprocal = true ∧ Batch.Priced h.order := by
  simp [Story.valid,Batch.price_iff,and_assoc]


def project (g : Ground Scale) : Remedy → Rules
  | .abandon => {abandon := limits g}
  | .suspend => {suspend := limits g}

theorem projected (g r) : cap (project g r) r = limits g := by
  cases r <;> rfl

def sale (h : Story) (g : Ground Scale) (r : Remedy) :=
  {h.order with rules := project g r}

def position (d : File) (h : Story) (v : Version) (r : Remedy) : Option Batch.Position := do
  if !h.valid then none else
  let g ← basis d h.point v (measure r)
  Batch.view .author r (sale h g r) h.xs h.cut

theorem position_iff (d h v r a) :
    position d h v r = some a ↔ h.valid = true ∧
      ∃ g, Based d h.point v (measure r) g ∧ Batch.Compatible h.order h.xs h.cut ∧
        ∃ z : Batch.Totals, Received h.order.lot h.cut h.xs z.taken ∧
        Received h.order.cash h.cut h.xs z.paid ∧
        Batch.protect .author r (sale h g r) z h.cut = a := by
  cases w : h.valid <;>
    simp [position,w,bind,Option.bind_eq_some,basis_iff,Batch.reading_iff]
  rfl



theorem measure_iff (d : File) (h : Story) (v r z n)
    (book : Batch.totals h.order h.xs h.cut = some z)
    (due : Batch.active h.order z h.cut) :
    (∃ m, position d h v r = some (.fixed m) ∧ n ≤ m) ↔
      h.valid = true ∧ n ≤ Batch.openPrice h.order z ∧
      ∃ g, Based d h.point v (measure r) g ∧ Extent (Batch.deficiency h.order z) n g := by
  have read (g) : Batch.view .author r (sale h g r) h.xs h.cut =
      some (.fixed (min (Batch.openPrice h.order z)
        (ceiling (limits g) (Batch.deficiency h.order z)))) := by
    have b : Batch.totals (sale h g r) h.xs h.cut = some z := book
    have a : Batch.active (sale h g r) z h.cut := due
    simp only [Batch.view,b,Option.map,Batch.author_limit _ _ _ _ a]
    simp only [sale,projected]
    rfl
  cases ok : h.valid
  · simp [position,ok]
  simp only [← basis_iff]
  cases b : basis d h.point v (measure r) <;>
    simp [position,b,ok,bind,Option.bind,read,Nat.le_min,extent_iff]



structure Notice where
  choice : Choice
  riskAtNotice : Bool
  harm : Harm
  deriving Repr, DecidableEq

def Story.full (h : Story) := h.valid && h.order.sequence == .calendar

def original (h : Story) : Case :=
  ⟨h.point.pairing,h.order.due,Batch.seen h.xs h.cut,{}⟩

def asRuled (h : Story) (u : Notice) (g : Ground Scale) :=
  {original h with law := project g u.choice.action}

def acts (h : Story) (u : Notice) (g : Ground Scale) :=
  effective (asRuled h u g) u.choice h.cut u.riskAtNotice



theorem acts_iff (h u g) : acts h u g = true ↔
    effective (original h) u.choice h.cut u.riskAtNotice = true ∧
    Extent h.point.pairing.second.units h.point.pairing.second.units g := by
  have plain (r : Remedy) (n) : n ≤ ceiling (cap (original h).law r) n := by
    cases r <;> exact Nat.le_refl _
  simp only [acts,effective_iff,Available,asRuled,projected,plain,true_and,extent_iff]
  change _ ↔ _ ∧ Extent (original h).p.second.units (original h).p.second.units g
  simp only [and_assoc,and_left_comm,and_comm]

def reaction (d : File) (h : Story) (v : Version) (u : Notice) : Option Status := do
  if !h.full then none else
  let g ← basis d h.point v (measure u.choice.action)
  some (change (asRuled h u g) (some u.choice) h.cut u.riskAtNotice)

def effect : Remedy → Status
  | .abandon => .dissolved
  | .suspend => .reserved

theorem reaction_iff (d h v u) :
    reaction d h v u = some (effect u.choice.action) ↔
      h.full = true ∧ ∃ g, Based d h.point v (measure u.choice.action) g ∧
        effective (original h) u.choice h.cut u.riskAtNotice = true ∧
        Extent h.point.pairing.second.units h.point.pairing.second.units g := by
  have step (g) :
      change (asRuled h u g) (some u.choice) h.cut u.riskAtNotice = effect u.choice.action ↔
      acts h u g = true := by
    simp only [change,acts]
    cases effective (asRuled h u g) u.choice h.cut u.riskAtNotice <;> cases u.choice.action <;> decide
  cases w : h.full <;>
    simp [reaction,w,bind,Option.bind_eq_some,basis_iff,step,acts_iff]


def debt (h : Story) (u : Notice) :=
  if h.full then audit .both (original h) u.harm u.choice h.cut u.riskAtNotice else none

def Owed (h : Story) (u : Notice) (n : Nat) :=
  h.full = true ∧ consistent (original h) u.harm u.choice h.cut = true ∧
  let ix := Redress.timedLoss (original h) u.harm
  Redress.demand ix.1 h.cut ix.2 u.harm.generalTests (shown (original h) h.cut) = some n

theorem debt_iff (h u n) : debt h u = some n ↔ Owed h u n := by
  cases w : h.full <;> simp [debt,Owed,w,Redress.ExchangeFile.compare]

def connects (r : Remedy) : Link → Bool
  | .exclude => false
  | .suspensionOnly => r == .suspend
  | .attach a => a == .both || r == .abandon

def Includes (r : Remedy) (l : Link) :=
  l = .attach .both ∨ (l = .attach .refusal ∧ r = .abandon) ∨
    (l = .suspensionOnly ∧ r = .suspend)

def Cites (d : File) (h : Story) (v : Version) (u : Notice) : Prop :=
  ∃ g l, Based d h.point v (measure u.choice.action) g ∧ Based d h.point v loss l ∧
    u.harm.missed.through u.choice.declaration.time = true ∧
    effective (original h) u.choice h.cut u.riskAtNotice = true ∧
    Extent h.point.pairing.second.units h.point.pairing.second.units g ∧
    Includes u.choice.action (enact (.attach v.attachment) l)



def damages (d : File) (h : Story) (v : Version) (u : Notice) : Option (Nat × Bool) := do
  let n ← debt h u
  let g ← basis d h.point v (measure u.choice.action)
  let l ← basis d h.point v loss
  some (n, u.harm.missed.through u.choice.declaration.time && acts h u g &&
    connects u.choice.action (enact (.attach v.attachment) l))

theorem connects_iff (r l) : connects r l = true ↔ Includes r l := by
  unfold Includes
  cases l with
  | exclude | suspensionOnly => cases r <;> decide
  | attach a => cases a <;> cases r <;> decide

theorem damages_iff (d h v u n b) :
    damages d h v u = some (n,b) ↔ Owed h u n ∧
    ∃ g l, Based d h.point v (measure u.choice.action) g ∧ Based d h.point v loss l ∧
      ((u.harm.missed.through u.choice.declaration.time = true ∧
       effective (original h) u.choice h.cut u.riskAtNotice = true ∧
       Extent h.point.pairing.second.units h.point.pairing.second.units g ∧
       Includes u.choice.action (enact (.attach v.attachment) l)) ↔ b = true) := by
  have why (g l) :
      (u.harm.missed.through u.choice.declaration.time && acts h u g &&
      connects u.choice.action (enact (.attach v.attachment) l)) = b ↔ _ := by
    exact Bool.eq_iff_iff
  simp only [damages,bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq,why,
    basis_iff,debt_iff,Bool.and_eq_true,acts_iff,connects_iff,and_assoc]
  constructor
  · rintro ⟨_,a,g,m,l,c,rfl,k⟩
    exact ⟨a,g,l,m,c,k⟩
  · rintro ⟨a,g,l,m,c,k⟩
    exact ⟨n,a,g,m,l,c,rfl,k⟩

theorem cited_iff (d h v u n) :
    damages d h v u = some (n,true) ↔ Owed h u n ∧ Cites d h v u := by
  simp only [damages_iff,Cites,iff_true]

theorem singleLoss (d h v u n b) (w : damages d h v u = some (n,b)) :
    debt h u = some n ∧ n + volume (duty (original h) u.harm) h.cut
      (paidSince (original h) u.harm h.cut) = u.harm.amount := by
  have k := ((damages_iff ..).mp w).1
  have z := (debt_iff ..).mpr k
  refine ⟨z,?_⟩
  rw [debt,if_pos k.1] at z
  exact account _ _ _ _ _ _ _ z


def citedAmount (d : File) (h : Story) (v : Version) (u : Notice) :=
  (damages d h v u).map (fun z => if z.2 then z.1 else 0)

theorem previous (d h v u n g l a)
    (amount : debt h u = some n)
    (time : u.harm.missed.through u.choice.declaration.time = true)
    (m : Based d h.point v (measure u.choice.action) g)
    (b : Based d h.point v loss l)
    (reading : enact (.attach v.attachment) l = .attach a) :
    citedAmount d h v u =
      some (supplemental a (asRuled h u g) u.choice h.cut u.riskAtNotice u.harm) := by
  have k := (debt_iff ..).mp amount
  have eq : current (asRuled h u g) u.harm h.cut = n := by
    change current (original h) u.harm h.cut = n
    simpa only [debt,k.1,audit,k.2.1,if_true,(no_duplicate ..).1,Option.some.injEq] using amount
  simp [citedAmount,damages,amount,(basis_iff ..).mpr m,(basis_iff ..).mpr b,time,
    reading,bind,Option.bind,Option.map,connects,supplemental,acts,eq]



def courtRule : Ground Barrier → Batch.Rule
  | .ordinary => {}
  | .statute x | .joint .binding x _ => {special := some (x == .lift)}
  | .contract x | .joint .waivable _ x => {agreed := some (x == .lift)}

theorem exception_iff (g) : Batch.exempt (courtRule g) = true ↔
    enact .retain g = .lift := by
  cases g with
  | ordinary => decide
  | statute x | contract x => cases x <;> decide
  | joint f x y => cases f <;> cases x <;> cases y <;> decide

structure Petition where
  claim : Batch.Claim
  hold : Option Batch.Hold
  deriving Repr, DecidableEq

def visible (h : Story) (a : Petition) :=
  a.hold.any fun e => e.delivery.time.through h.cut



def trialOrder (d : File) (h : Story) (v : Version) (a : Petition) :=
  if visible h a then
    (basis d h.point v (measure .suspend)).map fun g => sale h g .suspend
  else some h.order

def InForce (d : File) (h : Story) (v : Version) (a : Petition) (o : Batch.Order) :=
  (visible h a = false ∧ o = h.order) ∨
  (visible h a = true ∧ ∃ g, Based d h.point v (measure .suspend) g ∧ o = sale h g .suspend)

theorem trialOrder_iff (d h v a o) :
    trialOrder d h v a = some o ↔ InForce d h v a o := by
  simp only [InForce,← basis_iff]
  cases w : visible h a <;> cases i : basis d h.point v (measure .suspend) <;>
    simp [trialOrder,w,i,Option.map,eq_comm]

def hearing (d : File) (h : Story) (v : Version) (a : Petition) : Option Batch.Answer := do
  if !h.valid then none else
  let g ← basis d h.point v (court a.claim.side)
  let o ← trialOrder d h v a
  Batch.sue .accepted o (courtRule g) h.xs h.cut {} a.claim a.hold

def Supplied (o : Batch.Order) (z : Batch.Totals) (x : Batch.Claim) :=
  match x.side with
  | .seller => z.paid + x.amount ≤ Batch.acceptedValue o z
  | .buyer => (z.taken + x.amount) * o.unitPrice ≤ z.paid

theorem barrier_iff (g o xs z t) (x : Batch.Claim) :
    Batch.filterClaim .accepted o x.side (courtRule g) xs z t {} x.amount = true ↔
      enact .retain g = .lift ∨ Supplied o z x := by
  cases w : x.side <;>
    simp [Batch.filterClaim,exception_iff,Batch.jointJudgment,Batch.sufficient,
      Batch.author,Supplied,w,Batch.acceptedValue]



def MaySue (h : Story) (a : Petition) (g : Ground Barrier) (o : Batch.Order) :=
  let x := a.claim
  let b := Batch.sued o x.side
  EventKeys.Unique (Batch.trialKeys h.xs {} a.hold h.cut) ∧
  Batch.coveredClaim o h.xs h.cut x = true ∧
  ∃ z : Batch.Totals,
    (Batch.Compatible o h.xs h.cut ∧ Received o.lot h.cut h.xs z.taken ∧
      Received o.cash h.cut h.xs z.paid) ∧
    ∃ n, Batch.reserved o h.xs h.cut x.side a.hold = some n ∧
      b.deal = x.deal ∧ b.key = x.key ∧ b.creditor = x.fromPerson ∧ b.debtor = x.against ∧
      0 < x.amount ∧ Batch.input o x.side z h.cut = true ∧
      volume b h.cut h.xs + n + x.amount ≤ b.units ∧
      (enact .retain g = .lift ∨ Supplied o z x)

theorem hearing_iff (d h v a) : hearing d h v a = some .pass ↔
    h.valid = true ∧ ∃ g, Based d h.point v (court a.claim.side) g ∧
    ∃ o, InForce d h v a o ∧ MaySue h a g o := by
  cases k : h.valid <;>
    simp [hearing,k,bind,Option.bind_eq_some,basis_iff,trialOrder_iff,Batch.sue_iff,
      Batch.Passes,Batch.basedOnAcceptance,barrier_iff,MaySue]


theorem price_iff (o xs z t g n h k)
    (q : Batch.totals o xs t = some z) (div : Batch.divisible o = true)
    (given : Batch.reserved o xs t .seller h = some k) :
    Batch.sue .accepted o (courtRule g) xs t {} (Batch.priceClaim o n) h = some .pass ↔
      0 < n ∧ Batch.mature o z t = true ∧ z.paid + k + n ≤ o.cash.units ∧
      (enact .retain g = .lift ∨ z.paid + n ≤ Batch.acceptedValue o z) := by
  rw [Batch.Exception.admissible _ _ _ _ _ _ _ _ q div given]
  have e := exception_iff g
  rw [Batch.exempt_iff] at e
  simp only [← e,or_assoc]



inductive Move where
  | respond (u : Notice)
  | sue (a : Petition)
  deriving Repr, DecidableEq

structure Review (α : Type) where
  statute : Finding α
  contract : Finding α
  ground : Option (Ground α)
  deriving Repr, DecidableEq

def review {α : Type} [DecidableEq α] (d : File) (p : Point) (v : Version) (q : Question α) :
    Review α := ⟨inspect p .statute d.rows q,inspect p .contract d.rows q,basis d p v q⟩



def reference (d : File) (h : Story) (v : Version) (u : Notice) :=
  (damages d h v u).map Prod.snd

theorem reference_iff (d h v u n b) :
    debt h u = some n ∧ reference d h v u = some b ↔ damages d h v u = some (n,b) := by
  unfold reference
  cases k : damages d h v u with
  | none => simp
  | some pair =>
    obtain ⟨r,a⟩ := pair
    simp [Option.map,(singleLoss _ _ _ _ _ _ k).1]

inductive Result where
  | response (change : Option Status) (general : Option Nat) (special : Option Bool)
  | trial (reason : Review Barrier) (answer : Option Batch.Answer)
  deriving Repr, DecidableEq

structure Report where
  point : Point
  refusal : Review Scale
  suspension : Review Scale
  loss : Review Link
  refusalLimit : Option Batch.Position
  suspensionLimit : Option Batch.Position
  outcome : Result
  deriving Repr, DecidableEq

def report (d : File) (h : Story) (m : Move) (v : Version) : Report :=
  ⟨h.point,review d h.point v (measure .abandon),review d h.point v (measure .suspend),
    review d h.point v loss,position d h v .abandon,position d h v .suspend,
    match m with
    | .respond u => .response (reaction d h v u) (debt h u) (reference d h v u)
    | .sue a => .trial (review d h.point v (court a.claim.side)) (hearing d h v a)⟩

def evaluate (d : File) (h : Story) (m : Move) := run d h.point (report d h m)

theorem evaluate_iff (d h m v z) :
    (v,z) ∈ evaluate d h m ↔ (h.point,v) ∈ d.versions ∧ report d h m v = z :=
  run_iff ..

theorem oneTurn (d h m v a b)
    (x : (v,a) ∈ evaluate d h m) (y : (v,b) ∈ evaluate d h m) :
    a.point = h.point ∧ a = b := by
  obtain ⟨_,rfl⟩ := (evaluate_iff ..).mp x
  obtain ⟨_,rfl⟩ := (evaluate_iff ..).mp y
  exact ⟨rfl,rfl⟩

theorem appliedLoss (d h u v n) :
    (∃ z, (v,z) ∈ evaluate d h (.respond u) ∧
      z.outcome = .response (some (effect u.choice.action)) (some n) (some true)) ↔
    (h.point,v) ∈ d.versions ∧ Owed h u n ∧ Cites d h v u := by
  simp only [evaluate_iff]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,e⟩
    exact ⟨i,(cited_iff ..).mp ((reference_iff ..).mp (Result.response.inj e).2)⟩
  · rintro ⟨i,k,c⟩
    have r : reaction d h v u = some (effect u.choice.action) := by
      obtain ⟨g,_,b,_,_,e,t,_⟩ := c
      exact (reaction_iff ..).mpr ⟨k.1,g,b,e,t⟩
    have a := (reference_iff ..).mpr ((cited_iff ..).mpr ⟨k,c⟩)
    exact ⟨_,⟨i,rfl⟩,by simp only [report,r,a.1,a.2]⟩

theorem appliedSuit (d h a v) :
    (∃ z reason, (v,z) ∈ evaluate d h (.sue a) ∧ z.outcome = .trial reason (some .pass)) ↔
    (h.point,v) ∈ d.versions ∧ h.valid = true ∧
    ∃ g, Based d h.point v (court a.claim.side) g ∧ ∃ o, InForce d h v a o ∧ MaySue h a g o := by
  simp only [evaluate_iff,← hearing_iff]
  constructor
  · rintro ⟨_,_,⟨i,rfl⟩,e⟩
    exact ⟨i,(Result.trial.inj e).2⟩
  · rintro ⟨i,k⟩
    exact ⟨_,review d h.point v (court a.claim.side),⟨i,rfl⟩,by simp only [report,k]⟩




def holdNotice (e : Item Exit) (x : Harm) : Notice := ⟨⟨.suspend,e⟩,false,x⟩

def afterHold (h : Story) (e : Item Exit) (n : Nat) : Petition :=
  ⟨Batch.priceClaim h.order n,some ⟨e,h.order.cash.units⟩⟩

def together (d : File) (h : Story) (e : Item Exit) (x : Harm) (n : Nat) :=
  run d h.point fun v =>
    (report d h (.respond (holdNotice e x)) v,report d h (.sue (afterHold h e n)) v)

theorem together_iff (d h e x n v a b) :
    (v,a,b) ∈ together d h e x n ↔
    (v,a) ∈ evaluate d h (.respond (holdNotice e x)) ∧
    (v,b) ∈ evaluate d h (.sue (afterHold h e n)) := by
  simp only [together,run_iff,evaluate_iff,Prod.mk.injEq]
  exact ⟨fun ⟨i,l,r⟩ => ⟨⟨i,l⟩,i,r⟩,fun ⟨⟨i,l⟩,_,r⟩ => ⟨i,l,r⟩⟩

end Dogma.Exchange.DeviationBasis
