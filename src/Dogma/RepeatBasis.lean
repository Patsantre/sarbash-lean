import Dogma.ImmediateQuantifiers




set_option autoImplicit false
namespace Dogma.Repeat.Immediate.Grounds
open Life Life.Ledger Mixed Revision Integrated

def timelyBefore (r : Reading) (w : Facts) :=
  match r.trigger with
  | .dispatch => w.timelySend
  | .delivery => w.timelyDelivery

def personal (r : Reading) (w : Facts) :=
  !timelyBefore r w && match r.test with
    | .literal => true
    | .unaware => !w.delivered && !w.otherKnowledge
    | .causal => !w.delivered && !w.otherKnowledge && w.avertible

def Independent (r : Reading) (w : Facts) :=
  (match r.trigger with
    | .dispatch => w.timelySend=false
    | .delivery => w.timelyDelivery=false) ∧
   (match r.test with
    | .literal => True
    | .unaware => w.delivered=false ∧ w.otherKnowledge=false
    | .causal => w.delivered=false ∧ w.otherKnowledge=false ∧ w.avertible=true)

theorem personal_iff (r w) : personal r w=true ↔ Independent r w := by
  cases r with
  | mk t a => cases t <;> cases a <;> simp [personal,timelyBefore,Independent,and_assoc]

structure Row where
  sameFacts : Facts
  original : Rights
  shared : Proof
  separate : Proof
  deriving Repr, DecidableEq

def row (r : Reading) (h : Finding) (w : Facts) : Row :=
  ⟨w,decideRights r w,whenMissed h (decideRights r w).regress,
    whenMissed h (personal r w)⟩

def compare (i : Integrated.Request) (x : Link) (s : Packet) (r : Reading) :=
  (combine i x s r).map fun z =>
    (z.1,z.2,(worlds z.2.episode.file).map (row r (s.outcome r.trigger)))

theorem compare_iff (i x s r u o xs) :
    compare i x s r=.ok (u,o,xs) ↔
    combine i x s r=.ok (u,o) ∧
    xs=(worlds o.episode.file).map (row r (s.outcome r.trigger)) := by
  cases h : combine i x s r with
  | error => simp [compare,h,Except.map]
  | ok p =>
    cases p
    simp only [compare,h,Except.map,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩;exact ⟨⟨rfl,rfl⟩,rfl⟩
    rintro ⟨⟨rfl,rfl⟩,rfl⟩;exact ⟨rfl,rfl,rfl⟩

theorem oneWorld {i x s r u o xs} (h : compare i x s r=.ok (u,o,xs)) :
    ∃ z a, Integrated.Recorded i z ∧ z.passes strict=true ∧ Channel x s a ∧
      extract z a=.ok o.episode ∧ o.episode.second.id=x.repeatAt ∧
      (∀ y, y ∈ xs ↔ Public.Realizable z a o.episode y.sameFacts ∧
        MayClaim r y.sameFacts y.original ∧
        y.shared=whenMissed (s.outcome r.trigger) y.original.regress ∧
        y.separate=whenMissed (s.outcome r.trigger) (personal r y.sameFacts)) ∧
      (∀ p, p ∈ o.possible ↔ ∃ y ∈ xs, y.original=p) := by
  obtain ⟨ok,rfl⟩ := (compare_iff ..).mp h
  obtain ⟨z,a,c,_,_,d,e,_,_,hit,_,num,_,menu⟩ := oneCase _ _ _ _ _ _ ok
  refine ⟨z,a,d,e,c,hit,num,?_,?_⟩
  · intro y
    rw [List.mem_map]
    simp only [Public.Realizable,Positions.actual _ _ _ hit,worlds_iff,←rights_iff]
    constructor
    · rintro ⟨w,f,rfl⟩;exact ⟨f,rfl,rfl,rfl⟩
    · obtain ⟨w,q,p,k⟩ := y
      simp only
      rintro ⟨f,rfl,rfl,rfl⟩;exact ⟨w,f,rfl⟩
  · intro p
    rw [menu]
    simp only [Public.Realizable,←Positions.actual _ _ _ hit,←rights_iff]
    constructor
    · rintro ⟨w,f,rfl⟩;exact ⟨_,List.mem_map_of_mem _ ((worlds_iff ..).mpr f),rfl⟩
    · rintro ⟨y,a,rfl⟩
      obtain ⟨w,n,rfl⟩ := List.mem_map.mp a
      exact ⟨w,(worlds_iff ..).mp n,rfl⟩

theorem shown_iff (f allowed) : whenMissed f allowed=.shown ↔ f=.missed ∧ allowed=true := by
  cases f <;> cases allowed <;> decide

theorem contrast {i x s r u o xs y} (h : compare i x s r=.ok (u,o,xs)) (g : y ∈ xs) :
    (y.shared=.shown ↔ y.separate=.shown ∧ y.sameFacts.noRetention=true) ∧
    (y.separate=.shown ↔ s.outcome r.trigger=.missed ∧ Independent r y.sameFacts) ∧
    (y.original.refund=true ↔ y.sameFacts.noRetention=true) := by
  obtain ⟨_,_,_,_,_,_,_,all,_⟩ := oneWorld h
  obtain ⟨_,m,a,b⟩ := (all y).mp g
  have eq : y.original.regress=true ↔ y.sameFacts.noRetention=true ∧ Independent r y.sameFacts :=
    m.2
  rw [a,b,shown_iff,shown_iff,personal_iff,eq]
  exact ⟨⟨fun z => ⟨⟨z.1,z.2.2⟩,z.2.1⟩,fun z => ⟨z.1.1,z.2,z.1.2⟩⟩,Iff.rfl,m.1⟩



def backGate (y : Row) (received : Nat) :=
  y.separate==.shown && y.original.refund && decide (0<received)
theorem prerequisite {i x s r u o xs y} (h : compare i x s r=.ok (u,o,xs)) (g : y ∈ xs) (n) :
    backGate y n=true ↔ y.shared=.shown ∧ 0<n := by
  simp only [backGate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    (contrast h g).1,(contrast h g).2.2]
end Dogma.Repeat.Immediate.Grounds
