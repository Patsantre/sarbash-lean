
namespace SarbashD
abbrev Rules := List (Bool × Nat)
abbrev Trace := Nat × Nat
inductive Derive : Rules → Trace → Prop where
  | outside : Derive [] (0,0)
  | hit {v rs} : Derive ((true,v)::rs) (v,0)
  | pass {v w n rs} : Derive rs (w,n) → Derive ((false,v)::rs) (w,n+1)

def run : Rules → Trace
  | [] => (0,0)
  | (g,v)::rs => if g then (v,0) else ((run rs).1,(run rs).2+1)

theorem sound (rs : Rules) : Derive rs (run rs) := by
  induction rs with
  | nil => exact .outside
  | cons e rs ih =>
    obtain ⟨g,v⟩ := e
    cases g
    · exact .pass ih
    · exact .hit

theorem determined {rs t} (h : Derive rs t) : t = run rs := by
  induction h with
  | outside => rfl
  | hit => rfl
  | pass _ ih => rw [run, ← ih]; rfl

def Permits (rs : Rules) (v : Nat) : Prop := ∃ n, Derive rs (v,n)
theorem realizes (rs : Rules) : Permits rs (run rs).1 := ⟨_, sound rs⟩
theorem price {rs v} (h : Permits rs v) : v = (run rs).1 := by
  obtain ⟨n,d⟩ := h
  exact congrArg Prod.fst (determined d)

def Audit {α : Type} (law : α → Bool → Rules) : Prop :=
  (∀ x p, ∃ t, Derive (law x p) t ∧ ∀ u, Derive (law x p) u → u = t) ∧
  (∀ x, (∃ v, Permits (law x false) v ∧ Permits (law x true) v) ↔
    (run (law x false)).1 = (run (law x true)).1) ∧
  (∀ x, (run (law x false)).1 ≠ (run (law x true)).1 →
    (¬ ∃ v, Permits (law x false) v ∧ Permits (law x true) v) ∧
    (∃ v, Permits (law x false) v) ∧ (∃ v, Permits (law x true) v))
theorem audit {α : Type} (law : α → Bool → Rules) : Audit law := by
  refine ⟨fun x p => ⟨_, sound _, fun _ h => determined h⟩, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨v,h,k⟩
      exact (price h).symm.trans (price k)
    · intro eq
      exact ⟨_, realizes _, eq.symm ▸ realizes (law x true)⟩
  · intro x neq
    refine ⟨?_, ⟨_,realizes _⟩, ⟨_,realizes _⟩⟩
    rintro ⟨v,h,k⟩
    exact neq ((price h).symm.trans (price k))


def Example {α : Type} (law : α → Bool → Rules) (x : α) (a b : Nat) : Prop :=
  Permits (law x false) a ∧ Permits (law x true) b ∧
  (∀ v, Permits (law x false) v → v = a) ∧ (∀ w, Permits (law x true) w → w = b)
theorem exampleOf {α : Type} {law : α → Bool → Rules} {x : α} {a b : Nat}
    (u : (run (law x false)).1 = a) (v : (run (law x true)).1 = b) : Example law x a b := by
  subst a; subst b
  exact ⟨realizes _, realizes _, fun _ h => price h, fun _ h => price h⟩

def Minimal (P Q R : Bool → Bool → Prop) : Prop :=
  (¬ ∃ x y, P x y ∧ Q x y ∧ R x y) ∧
  (∃ x y, Q x y ∧ R x y) ∧ (∃ x y, P x y ∧ R x y) ∧ (∃ x y, P x y ∧ Q x y)
theorem chain : Minimal (fun x _ => x) (fun x y => x = true → y = true) (fun _ y => y = false) := by
  refine ⟨?_, ⟨false,false,by decide, rfl⟩, ⟨true,false,rfl,rfl⟩, ⟨true,true,rfl,by decide⟩⟩
  rintro ⟨x,y,h,k,l⟩
  exact Bool.noConfusion ((k h).symm.trans l)
theorem opposed : Minimal (fun x _ => x) (fun _ y => y) (fun x y => ¬(x = true ∧ y = true)) := by
  refine ⟨?_, ⟨false,true,rfl,by decide⟩, ⟨true,false,rfl,by decide⟩, ⟨true,true,rfl,rfl⟩⟩
  rintro ⟨x,y,h,k,l⟩
  exact l ⟨h,k⟩



def Joint (p q y : Bool) : Prop :=
  (p = true → y = true) ∧ (q = true → y = false)
def Collision {α : Type} (P Q : α → Bool) (x c : α) : Prop :=
  (∀ z, (¬ ∃ y, Joint (P z) (Q z) y) ↔ P z = true ∧ Q z = true) ∧
  (¬ ∃ y, Joint (P x) (Q x) y) ∧
  (∃ y, (P x = true → y = true)) ∧
  (∃ y, (Q x = true → y = false)) ∧
  (∃ y, Joint (P c) (Q c) y)

theorem collisionOf {α : Type} {P Q : α → Bool} {x c : α}
    (over : P x = true ∧ Q x = true) (apart : ¬(P c = true ∧ Q c = true)) :
    Collision P Q x c := by
  have iffConflict (p q : Bool) :
      (¬ ∃ y, Joint p q y) ↔ p = true ∧ q = true := by
    cases p <;> cases q <;> unfold Joint <;> decide
  refine ⟨fun z => iffConflict _ _, (iffConflict _ _).mpr over,
    ⟨true,fun _ => rfl⟩, ⟨false,fun _ => rfl⟩, ?_⟩
  cases h : P c with
  | true =>
    exact ⟨true, fun _ => rfl, fun e => False.elim (apart ⟨h,e⟩)⟩
  | false =>
    exact ⟨false, fun e => Bool.noConfusion e, fun _ => rfl⟩


namespace M3190
structure Facts where
  demand : Bool
  refusal : Bool
  timeout : Bool
  setoff : Bool
  debit : Bool
def sample : Facts := ⟨true, true, false, true, false⟩
def control : Facts := {sample with setoff := false}
def law (z : Facts) (alt : Bool) : Rules :=
  [(decide (z.demand ∧ (z.refusal ∨ z.timeout) ∧ (alt ∨ (¬z.setoff ∧ ¬z.debit))), 1)]
theorem check : Audit law ∧ sample ≠ control ∧
    Example law sample 0 1 ∧ Example law control 1 1 := by
  exact ⟨audit law, fun h => (by decide : sample.setoff ≠ control.setoff) (congrArg Facts.setoff h),
    exampleOf rfl rfl, exampleOf rfl rfl⟩
#print axioms SarbashD.M3190.check


def scope (z : Facts) : Prop := z.setoff = false ∧ z.debit = false
theorem boundary :
    (∃ z, scope z) ∧
    (∀ z : Facts, scope z → ((run (law z false)).1 = (run (law z true)).1)) := by
  constructor
  · first | exact ⟨sample, by unfold scope; decide⟩ | exact ⟨control, by unfold scope; decide⟩
  · unfold scope
    rintro z ⟨h0,h1⟩
    simp [law, run, *] <;> (repeat split) <;> omega
#print axioms SarbashD.M3190.boundary
end M3190


namespace M3205
structure Facts where
  limitDay : Nat
  sent : Nat
  receipt : Nat
  refusal : Bool
  blocked : Bool
def sample : Facts := ⟨5, 4, 6, false, false⟩
def control : Facts := {sample with receipt := 5}
def law (z : Facts) (alt : Bool) : Rules :=
  [(decide (z.blocked), 0),
   (decide (z.refusal ∨ z.limitDay < (if alt then z.sent else z.receipt)), 1)]
theorem check : Audit law ∧ sample ≠ control ∧
    Example law sample 1 0 ∧ Example law control 0 0 := by
  exact ⟨audit law, fun h => (by decide : sample.receipt ≠ control.receipt) (congrArg Facts.receipt h),
    exampleOf rfl rfl, exampleOf rfl rfl⟩
#print axioms SarbashD.M3205.check


def scope (z : Facts) : Prop := z.blocked = false ∧ z.limitDay < z.receipt
theorem boundary :
    (∃ z, scope z) ∧
    (∀ z : Facts, scope z → ((run (law z false)).1 = 1)) := by
  constructor
  · first | exact ⟨sample, by unfold scope; decide⟩ | exact ⟨control, by unfold scope; decide⟩
  · unfold scope
    rintro z ⟨h0,h1⟩
    simp [law, run, *] <;> (repeat split) <;> omega
#print axioms SarbashD.M3205.boundary


theorem detail (z : Facts) (h : z.blocked = false) (k : z.refusal = false)
    (s : z.sent ≤ z.limitDay) (r : z.limitDay < z.receipt) :
    (run (law z false)).1 = 1 ∧ (run (law z true)).1 = 0 := by
  simp [run,law,h,k,Nat.not_lt.mpr s,r]
#print axioms SarbashD.M3205.detail
end M3205


namespace M3210
structure Facts where
  debt : Nat
  offsetAmt : Nat
  collect : Nat
def sample : Facts := ⟨100, 40, 0⟩
def control : Facts := {sample with offsetAmt := 100}
def law (z : Facts) (alt : Bool) : Rules :=
  [(decide (alt ∧ 0 < z.offsetAmt + z.collect), 0),
   (decide (True), z.debt - z.offsetAmt - z.collect)]
theorem check : Audit law ∧ sample ≠ control ∧
    Example law sample 60 0 ∧ Example law control 0 0 := by
  exact ⟨audit law, fun h => (by decide : sample.offsetAmt ≠ control.offsetAmt) (congrArg Facts.offsetAmt h),
    exampleOf rfl rfl, exampleOf rfl rfl⟩
#print axioms SarbashD.M3210.check


def scope (_z : Facts) : Prop := True
theorem boundary :
    (∃ z, scope z) ∧
    (∀ z : Facts, scope z → ((run (law z false)).1 ≤ z.debt ∧ (run (law z true)).1 ≤ (run (law z false)).1)) := by
  constructor
  · first | exact ⟨sample, by unfold scope; decide⟩ | exact ⟨control, by unfold scope; decide⟩
  · unfold scope
    intro z _
    simp [law, run, *] <;> (repeat split) <;> omega
#print axioms SarbashD.M3210.boundary
end M3210


namespace M3220
structure Facts where
  recourse : Bool
  defense : Bool
  warned : Bool
  sued : Bool
  joined : Bool
def sample : Facts := ⟨true, true, true, true, false⟩
def control : Facts := {sample with joined := true}
def law (z : Facts) (alt : Bool) : Rules :=
  [(decide (z.recourse ∧ z.defense ∧ (¬z.warned ∨ (z.sued ∧ ¬z.joined ∧ ¬alt))), 1)]
theorem check : Audit law ∧ sample ≠ control ∧
    Example law sample 1 0 ∧ Example law control 0 0 := by
  exact ⟨audit law, fun h => (by decide : sample.joined ≠ control.joined) (congrArg Facts.joined h),
    exampleOf rfl rfl, exampleOf rfl rfl⟩
#print axioms SarbashD.M3220.check


def scope (z : Facts) : Prop := z.joined = true
theorem boundary :
    (∃ z, scope z) ∧
    (∀ z : Facts, scope z → ((run (law z false)).1 = (run (law z true)).1)) := by
  constructor
  · first | exact ⟨sample, by unfold scope; decide⟩ | exact ⟨control, by unfold scope; decide⟩
  · unfold scope
    rintro z h
    simp [law, run, *] <;> (repeat split) <;> omega
#print axioms SarbashD.M3220.boundary
end M3220


namespace M3235
structure Facts where
  refusal : Bool
  insufficient : Bool
def sample : Facts := ⟨true, false⟩
def control : Facts := {sample with insufficient := true}
def law (z : Facts) (alt : Bool) : Rules :=
  [(decide (if alt then (z.refusal ∨ z.insufficient) else (z.refusal ∧ z.insufficient)), 1)]
theorem check : Audit law ∧ sample ≠ control ∧
    Example law sample 0 1 ∧ Example law control 1 1 := by
  exact ⟨audit law, fun h => (by decide : sample.insufficient ≠ control.insufficient) (congrArg Facts.insufficient h),
    exampleOf rfl rfl, exampleOf rfl rfl⟩
#print axioms SarbashD.M3235.check


def scope (z : Facts) : Prop := z.refusal = true ∧ z.insufficient = true
theorem boundary :
    (∃ z, scope z) ∧
    (∀ z : Facts, scope z → ((run (law z false)).1 = 1 ∧ (run (law z true)).1 = 1)) := by
  constructor
  · first | exact ⟨sample, by unfold scope; decide⟩ | exact ⟨control, by unfold scope; decide⟩
  · unfold scope
    rintro z ⟨h0,h1⟩
    simp [law, run, *] <;> (repeat split) <;> omega
#print axioms SarbashD.M3235.boundary
end M3235


namespace M3240
structure Facts where
  loss : Nat
  statutory : Nat
  agreed : Nat
  consumer : Bool
  advance : Bool
  intent : Bool
def sample : Facts := ⟨12, 8, 5, false, true, false⟩
def control : Facts := {sample with consumer := true}
def law (z : Facts) (alt : Bool) : Rules :=
  [(decide (alt ∨ (z.advance ∧ (z.consumer ∨ z.intent))), min z.loss z.statutory),
   (decide (True), min z.loss (min z.statutory z.agreed))]
theorem check : Audit law ∧ sample ≠ control ∧
    Example law sample 5 8 ∧ Example law control 8 8 := by
  exact ⟨audit law, fun h => (by decide : sample.consumer ≠ control.consumer) (congrArg Facts.consumer h),
    exampleOf rfl rfl, exampleOf rfl rfl⟩
#print axioms SarbashD.M3240.check


def scope (_z : Facts) : Prop := True
theorem boundary :
    (∃ z, scope z) ∧
    (∀ z : Facts, scope z → ((run (law z false)).1 ≤ z.statutory ∧ (run (law z true)).1 ≤ z.statutory)) := by
  constructor
  · first | exact ⟨sample, by unfold scope; decide⟩ | exact ⟨control, by unfold scope; decide⟩
  · unfold scope
    intro z _
    simp [law, run, *] <;> (repeat split) <;> omega
#print axioms SarbashD.M3240.boundary
end M3240


namespace M3252
structure Facts where
  adhesion : Bool
  consumer : Bool
  statute : Bool
  deal : Nat
  eventDay : Nat
def sample : Facts := ⟨true, false, true, 1, 2⟩
def control : Facts := {sample with deal := 3}
def law (z : Facts) (alt : Bool) : Rules :=
  [(decide (z.statute ∧ z.deal < z.eventDay ∧ (z.consumer ∨ (z.adhesion ∧ ¬alt))), 1)]
theorem check : Audit law ∧ sample ≠ control ∧
    Example law sample 1 0 ∧ Example law control 0 0 := by
  exact ⟨audit law, fun h => (by decide : sample.deal ≠ control.deal) (congrArg Facts.deal h),
    exampleOf rfl rfl, exampleOf rfl rfl⟩
#print axioms SarbashD.M3252.check


def scope (z : Facts) : Prop := z.eventDay ≤ z.deal
theorem boundary :
    (∃ z, scope z) ∧
    (∀ z : Facts, scope z → ((run (law z false)).1 = 0 ∧ (run (law z true)).1 = 0)) := by
  constructor
  · first | exact ⟨sample, by unfold scope; decide⟩ | exact ⟨control, by unfold scope; decide⟩
  · unfold scope
    rintro z h
    simp [law, run, Nat.not_lt.mpr h]
#print axioms SarbashD.M3252.boundary
end M3252


namespace M3260
structure Facts where
  lawful : Bool
  allMeasures : Bool
  grade : Nat
  afterPickup : Bool
def sample : Facts := ⟨false, false, 1, true⟩
def control : Facts := {sample with afterPickup := false}
def law (z : Facts) (alt : Bool) : Rules :=
  [(decide (z.lawful ∨ z.allMeasures), 0),
   (decide (z.afterPickup ∧ ¬alt ∧ z.grade < 2), 0),
   (decide (z.grade > 0), 1)]
theorem check : Audit law ∧ sample ≠ control ∧
    Example law sample 0 1 ∧ Example law control 1 1 := by
  exact ⟨audit law, fun h => (by decide : sample.afterPickup ≠ control.afterPickup) (congrArg Facts.afterPickup h),
    exampleOf rfl rfl, exampleOf rfl rfl⟩
#print axioms SarbashD.M3260.check


def scope (z : Facts) : Prop := z.afterPickup = true ∧ z.grade = 1
theorem boundary :
    (∃ z, scope z) ∧
    (∀ z : Facts, scope z → ((run (law z false)).1 = 0)) := by
  constructor
  · first | exact ⟨sample, by unfold scope; decide⟩ | exact ⟨control, by unfold scope; decide⟩
  · unfold scope
    rintro z ⟨h0,h1⟩
    simp [law, run, *] <;> (repeat split) <;> omega
#print axioms SarbashD.M3260.boundary
end M3260


namespace M3283
structure Facts where
  trader : Bool
  business : Bool
  innocentProved : Bool
  forceProved : Bool
def sample : Facts := ⟨true, false, true, false⟩
def control : Facts := {sample with business := true}
def law (z : Facts) (alt : Bool) : Rules :=
  [(decide (z.trader ∧ (z.business ∨ alt)), if z.forceProved then 1 else 0),
   (decide (z.innocentProved), 1)]
theorem check : Audit law ∧ sample ≠ control ∧
    Example law sample 1 0 ∧ Example law control 0 0 := by
  exact ⟨audit law, fun h => (by decide : sample.business ≠ control.business) (congrArg Facts.business h),
    exampleOf rfl rfl, exampleOf rfl rfl⟩
#print axioms SarbashD.M3283.check


def scope (z : Facts) : Prop := z.business = true
theorem boundary :
    (∃ z, scope z) ∧
    (∀ z : Facts, scope z → ((run (law z false)).1 = (run (law z true)).1)) := by
  constructor
  · first | exact ⟨sample, by unfold scope; decide⟩ | exact ⟨control, by unfold scope; decide⟩
  · unfold scope
    rintro z h
    simp [law, run, *] <;> (repeat split) <;> omega
#print axioms SarbashD.M3283.boundary
end M3283


namespace M3296
structure Facts where
  excluded : Bool
  extraordinary : Bool
  unavoidable : Bool
  impossible : Bool
  proofDone : Bool
def sample : Facts := ⟨false, true, false, true, true⟩
def control : Facts := {sample with unavoidable := true}
def law (z : Facts) (alt : Bool) : Rules :=
  [(decide (¬z.excluded ∧ z.proofDone ∧ z.extraordinary ∧ z.impossible ∧ (z.unavoidable ∨ alt)), 1)]
theorem check : Audit law ∧ sample ≠ control ∧
    Example law sample 0 1 ∧ Example law control 1 1 := by
  exact ⟨audit law, fun h => (by decide : sample.unavoidable ≠ control.unavoidable) (congrArg Facts.unavoidable h),
    exampleOf rfl rfl, exampleOf rfl rfl⟩
#print axioms SarbashD.M3296.check


def scope (z : Facts) : Prop := z.unavoidable = true
theorem boundary :
    (∃ z, scope z) ∧
    (∀ z : Facts, scope z → ((run (law z false)).1 = (run (law z true)).1)) := by
  constructor
  · first | exact ⟨sample, by unfold scope; decide⟩ | exact ⟨control, by unfold scope; decide⟩
  · unfold scope
    rintro z h
    simp [law, run, *] <;> (repeat split) <;> omega
#print axioms SarbashD.M3296.boundary
end M3296


namespace M3310
structure Facts where
  advance : Bool
  intent : Bool
  foreseen : Bool
  limits : Bool
def sample : Facts := ⟨true, false, true, true⟩
def control : Facts := {sample with intent := true}
def law (z : Facts) (alt : Bool) : Rules :=
  [(decide (z.advance ∧ z.limits ∧ (z.intent ∨ (alt ∧ z.foreseen))), 1)]
theorem check : Audit law ∧ sample ≠ control ∧
    Example law sample 0 1 ∧ Example law control 1 1 := by
  exact ⟨audit law, fun h => (by decide : sample.intent ≠ control.intent) (congrArg Facts.intent h),
    exampleOf rfl rfl, exampleOf rfl rfl⟩
#print axioms SarbashD.M3310.check


def scope (z : Facts) : Prop := z.intent = true
theorem boundary :
    (∃ z, scope z) ∧
    (∀ z : Facts, scope z → ((run (law z false)).1 = (run (law z true)).1)) := by
  constructor
  · first | exact ⟨sample, by unfold scope; decide⟩ | exact ⟨control, by unfold scope; decide⟩
  · unfold scope
    rintro z h
    simp [law, run, *] <;> (repeat split) <;> omega
#print axioms SarbashD.M3310.boundary
end M3310

end SarbashD
