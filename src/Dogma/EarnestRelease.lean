import Dogma.EarnestPurpose




set_option autoImplicit false
namespace Dogma.Earnest
inductive Side where | giver | taker deriving DecidableEq, Repr
inductive Outcome where
  | agreement | neutral | creditorFault | delay | broken (who : Option Side)
  deriving DecidableEq, Repr
inductive Syntax where | combined | detached deriving DecidableEq, Repr
inductive Response where
  | notEarnest | outside | moreFacts | refund | afterStart | responsible (who : Side) | special
  deriving DecidableEq, Repr

def response (v : Syntax) (kind : Finding) (why : Outcome) (started : Option Bool) :=
  if kind == Finding.outsidePrice then Response.moreFacts
  else if kind != Finding.earnest then Response.notEarnest
  else match why with
  | .creditorFault => .special
  | .delay => .outside
  | .broken none => .moreFacts
  | .broken (some w) => .responsible w
  | .agreement | .neutral =>
    if why=Outcome.neutral ∧ v=Syntax.detached then .refund
    else match started with
      | some false => .refund | some true => .afterStart | none => .moreFacts
theorem restore_iff (v k o a) : response v k o a=.refund ↔
    k=.earnest ∧ (o=.agreement ∨ o=.neutral) ∧
      (a=some false ∨ o=.neutral ∧ v=.detached) := by
  cases k <;> cases o with
  | broken s => cases s <;> simp [response]
  | _ => cases v <;> cases a with
    | none => decide
    | some b => cases b <;> decide

theorem liable_iff (v k o a w) :
    response v k o a=.responsible w ↔ k=.earnest ∧ o=.broken (some w) := by
  cases k <;> cases o with
  | broken s => cases s <;> simp [response]
  | _ => cases v <;> cases a with
    | none => simp [response]
    | some b => cases b <;> simp [response]

def incident (r : Reach) (issue : Secured) (v : Syntax) (o : Outcome) (started : Bool) :=
  response v .earnest o (some (began r issue (effect 7 10 .earnest false) started))
theorem distinction :
    incident .obligation .goods .combined .agreement false=.refund ∧
    incident .obligation .price .combined .agreement false=.afterStart ∧
    incident .contract .goods .combined .agreement false=.afterStart ∧
    incident .obligation .goods .combined .neutral true=.afterStart ∧
    incident .obligation .goods .detached .neutral true=.refund ∧
    incident .obligation .goods .detached .agreement true=.afterStart ∧
    incident .obligation .goods .detached .creditorFault false=.special ∧
    response .combined .earnest .neutral none=.moreFacts ∧
    response .combined .earnest .delay (some false)=.outside ∧
    response .combined .earnest (.broken none) (some false)=.moreFacts ∧
    response .combined .advance (.broken (some .giver)) (some false)=.notEarnest := by
  repeat' first | apply And.intro | rfl

inductive Scope where | text | author deriving DecidableEq, Repr
inductive IntentFinding where | absence | intentional | unknown deriving DecidableEq, Repr
def sanction (r : Scope) (preAgreed : Bool) (intent : IntentFinding) (half : Bool) (z : Nat) :=
  if !half || r==Scope.text || (preAgreed && intent==IntentFinding.intentional) then some z
  else if (preAgreed && intent==IntentFinding.unknown) || z%2 != 0 then none
  else some (z/2)

theorem decrease (r pre intent half z n) (smaller : n<z) :
    sanction r pre intent half z=some n ↔
    half=true ∧ r=.author ∧ (pre=false ∨ intent=.absence) ∧ z=2*n := by
  cases r <;> cases pre <;> cases intent <;> cases half <;>
    simp [sanction] <;> try omega
  all_goals split <;> simp_all <;> omega

inductive Offset where | original | penalty | undecided | double | cumulative deriving DecidableEq, Repr
def extra (basis : Offset) (z fine loss : Nat) : Option Nat :=
  match basis with
  | .original => some (loss-z)
  | .penalty => some (loss-fine)
  | .double => some (loss-(z+fine))
  | .cumulative => some loss
  | .undecided => if loss-z=loss-fine then some (loss-z) else none

theorem certain (z p l k) :
    extra .undecided z p l=some k ↔ l-z=k ∧ l-p=k := by
  unfold extra
  simp
  omega
structure Parts where
  principal : Nat
  retained : Nat
  separate : Nat
  deriving Repr, DecidableEq
def splitCash (s : Side) (z fine : Nat) :=
  match s with
  | .giver => Parts.mk (z-fine) (min z fine) (fine-z)
  | .taker => Parts.mk z 0 fine

theorem two_accounts (s z p) :
    let a := splitCash s z p
    a.retained+a.principal=z ∧ a.retained+a.separate=p := by
  cases s <;> simp [splitCash] <;> omega
theorem equal_cost (s z l) :
    let a := splitCash s z z
    a.retained+a.separate+(l-z)=max z l := by
  have h := (two_accounts s z z).2
  omega
def collected (s : Side) (z funds : Nat) :=
  let a := splitCash s z z
  (a.retained,min funds (a.principal+a.separate))

theorem mirrors :
    splitCash .giver 10 10=⟨0,10,0⟩ ∧ splitCash .taker 10 10=⟨10,0,10⟩ ∧
    extra .original 10 10 15=some 5 ∧ extra .double 10 10 15=some 0 ∧
    extra .cumulative 10 10 15=some 15 ∧
    sanction .author true .absence true 10=some 5 ∧ splitCash .taker 10 5=⟨10,0,5⟩ ∧
    sanction .text true .absence true 10=some 10 ∧
    sanction .author true .intentional true 10=some 10 ∧
    sanction .author true .unknown true 10=none ∧ sanction .author true .absence true 9=none ∧
    extra .undecided 50 25 20=some 0 ∧ extra .undecided 50 25 80=none ∧
    collected .giver 10 0=(10,0) ∧ collected .taker 10 0=(0,0) := by
  repeat' first | apply And.intro | rfl
def priorDefault (c started : Nat) :=
  let o := match c with | 0 => Outcome.agreement | 1 => .neutral | 2 => .delay
                         | 3 => .broken (some .giver) | _ => .broken (some .taker)
  let b := if started=2 then none else some (started==1)
  let status := response .combined .earnest o b
  if status=Response.outside then [2,0,0,0,0]
  else if b=none then [4,0,0,0,0]
  else if b=some true then [3,0,0,0,0]
  else match status with
    | .refund => [1,50,0,0,0]
    | .responsible s =>
      let x := splitCash s 50 50
      [1,x.principal,x.retained,x.separate,(extra .original 50 50 80).getD 0]
    | _ => []
def priorLoss (mode gives loss absence : Nat) : Option (List Nat) := do
  let p ← sanction .author true (if absence=1 then .absence else .intentional) true 50
  let x := splitCash (if gives=1 then .giver else .taker) 50 p
  let b := if mode=0 then Offset.undecided else if mode=1 then .original else .penalty
  let d := extra b 50 p loss
  return [x.principal,x.retained,x.separate,d.isSome.toNat,d.getD 0,((d.map fun y => y+p).getD 0)]

theorem comparison :
    priorDefault 2 2=[2,0,0,0,0] ∧ priorDefault 3 2=[4,0,0,0,0] ∧
    priorDefault 3 0=[1,0,50,0,30] ∧ priorDefault 4 0=[1,50,0,50,30] ∧
    priorLoss 0 0 20 1=some [50,0,25,1,0,25] ∧
    priorLoss 0 0 80 1=some [50,0,25,0,0,0] := by
  repeat' first | apply And.intro | rfl


inductive Threshold where | any | refundOnly deriving Repr, DecidableEq
def remedy (u : Threshold) (v : Syntax) (k : Finding) (o : Outcome) (a : Option Bool) :=
  match response v k o a with
  | .responsible w =>
    if u=Threshold.refundOnly ∨ a=some false then Response.responsible w
    else if a=some true then .afterStart else .moreFacts
  | z => z
theorem remedy_iff (u v k o a w) : remedy u v k o a=.responsible w ↔
    k=.earnest ∧ o=.broken (some w) ∧ (u=.refundOnly ∨ a=some false) := by
  rw [← and_assoc,← liable_iff v k o a w]
  cases h : response v k o a <;> simp [remedy,h]
  split <;> simp_all
  split <;> simp_all

def opposed (a b : Intent) :=
  match a,b with
  | .earnest,.advance | .advance,.earnest => true
  | _,_ => false
def conflict (s : Sale) (seen : Moment) (e : Evidence) :=
  opposed (readAs s seen {e with conclusion:=none}) (readAs s seen e)



def defaultParts (u : Threshold) (s : Sale) (p : Payment) (t seen : Moment)
    (e : Evidence) (w : Side) (a : Option Bool) (loss : Nat) :=
  let k := classify .presumptive s p t seen e
  let z := amount s p t
  if t.through seen ∧ conflict s seen e=false ∧ remedy u .combined k (.broken (some w)) a=.responsible w then
    some (splitCash w z z,loss-z)
  else none
theorem default_iff (u s p t seen e w a loss y) : defaultParts u s p t seen e w a loss=some y ↔
    t.through seen=true ∧ conflict s seen e=false ∧ 0<amount s p t ∧ amount s p t≤s.price ∧ readAs s seen e=.earnest ∧
    (u=.refundOnly ∨ a=some false) ∧
    (splitCash w (amount s p t) (amount s p t),loss-amount s p t)=y := by
  simp [defaultParts,remedy_iff,affirmative,and_assoc]
theorem normalPair (s p d seen e a loss) :
    let z := amount s p d
    (defaultParts .refundOnly s p d seen e .giver a loss=some (⟨0,z,0⟩,loss-z) ∧
     defaultParts .refundOnly s p d seen e .taker a loss=some (⟨z,0,z⟩,loss-z)) ↔
     d.through seen=true ∧ conflict s seen e=false ∧ 0<z ∧ z≤s.price ∧ readAs s seen e=.earnest ∧ p.payer≠p.recipient := by
  intro z
  simp [default_iff,splitCash,z]
  intro _ _ h _ _
  have r := (paid s p d (amount s p d) h).mp rfl
  exact fun eq => r.2.2.2.2.2.1 (r.2.1.symm.trans (eq.trans r.2.2.1))

theorem noFutureTransfer :
    let result := fun t => defaultParts .refundOnly sale (transfer 10) t ⟨2,1⟩
      (caseProof .other) .taker none 15
    result ⟨2,2⟩=none ∧ result ⟨2,1⟩=some (⟨10,0,10⟩,5) ∧
      result ⟨1,1⟩=some (⟨10,0,10⟩,5) := by
  repeat' first | apply And.intro | rfl

theorem notSelf :
    defaultParts .refundOnly {sale with seller:=1} {transfer 10 with recipient:=1}
      ⟨1,1⟩ ⟨2,1⟩ (caseProof .other) .taker none 15=none ∧
    defaultParts .refundOnly sale (transfer 10) ⟨1,1⟩ ⟨2,1⟩ (caseProof .other)
      .taker none 15=some (⟨10,0,10⟩,5) := by
  repeat' first | apply And.intro | rfl

theorem proved :
    let z := fun u a w n =>
      defaultParts u sale (transfer n) ⟨1,1⟩ ⟨2,1⟩ (caseProof .other) w a 15
    z .any (some true) .taker 10=none ∧
    z .refundOnly (some true) .taker 10=some (⟨10,0,10⟩,5) ∧
    z .refundOnly none .giver 10=some (⟨0,10,0⟩,5) ∧
    z .any (some false) .taker 10=some (⟨10,0,10⟩,5) ∧
    z .refundOnly (some false) .taker 101=none := by
  repeat' first | apply And.intro | rfl



def afterDue (s : Sale) (p : Payment) (t seen : Moment) (e : Evidence)
    (w : Side) (established : Option Moment) (loss : Nat) :=
  if established.any (fun d => s.due.earlier d && d.through t && p.transferred.through d) then
    defaultParts .refundOnly s p t seen e w none loss
  else none

theorem afterDue_iff (s p t seen e w established loss y) :
    afterDue s p t seen e w established loss=some y ↔
      (∃ d, established=some d ∧ s.due.earlier d=true ∧ d.through t=true ∧
        p.transferred.through d=true) ∧ t.through seen=true ∧ conflict s seen e=false ∧
      0<amount s p t ∧ amount s p t≤s.price ∧ readAs s seen e=.earnest ∧
      (splitCash w (amount s p t) (amount s p t),loss-amount s p t)=y := by
  have cond (b : Prop) [Decidable b] (z : Option (Parts × Nat)) :
      (if b then z else none)=some y ↔ b ∧ z=some y := by split <;> simp_all
  cases established <;> simp [afterDue,Option.any,cond,default_iff,and_assoc]

theorem lateSale :
    let exactTime := fun d w => afterDue sale (transfer 10) ⟨9,1⟩ ⟨9,1⟩
      (caseProof .other) w d 15
    exactTime none .giver=none ∧ exactTime (some ⟨8,1⟩) .giver=none ∧
    exactTime (some ⟨8,2⟩) .taker=none ∧ exactTime (some ⟨9,2⟩) .giver=none ∧
    exactTime (some ⟨8,3⟩) .taker=some (⟨10,0,10⟩,5) ∧
    exactTime (some ⟨9,1⟩) .giver=some (⟨0,10,0⟩,5) ∧
    exactTime (some ⟨9,1⟩) .taker=some (⟨10,0,10⟩,5) := by
  intro exactTime; repeat' first | apply And.intro | rfl
end Dogma.Earnest
