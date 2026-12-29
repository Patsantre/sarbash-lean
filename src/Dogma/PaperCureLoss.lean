import Dogma.PaperCureClock




set_option autoImplicit false
namespace Dogma.Personal.PaperCure
open LaterPapers Papers.Listing Transfer

inductive Period where
  | original | contract
  deriving Repr, DecidableEq

inductive Lens where
  | atExpense | fromDelay
  deriving Repr, DecidableEq

structure Reading where
  lens : Lens
  keepPast : Evidence
  silence : Silence
  deriving Repr, DecidableEq



inductive Track where
  | ordinary | kept | released | revised (a : Term)
  deriving Repr, DecidableEq

def Track.rule (x : Input) : Track → Rule
  | .revised a => .agreed a
  | _ => .usual x.ordinary

def selectTrack (x : Input) (e : Episode) (o : Period) (keep : Evidence) (now : Rule) :
    Option Track :=
  match o, now with
  | .original, .usual _ => some .ordinary
  | .original, .agreed a =>
    if x.ordinary.earlier a.pact.agreed then
      match keep with
      | .yes => some .kept
      | .no => some .released
      | _ => none
    else none
  | .contract, .agreed a =>
    if a.pact.agreed.through e.atTime then some (.revised a) else none
  | .contract, .usual _ => none

def PeriodFacts (x : Input) (e : Episode) (o : Period) (keep : Evidence) (now : Rule)
    (w : Track) : Prop :=
  match now, w with
  | .usual _, .ordinary => o = .original
  | .agreed a, .kept =>
    o = .original ∧ x.ordinary.earlier a.pact.agreed = true ∧ keep = .yes
  | .agreed a, .released =>
    o = .original ∧ x.ordinary.earlier a.pact.agreed = true ∧ keep = .no
  | .agreed a, .revised b => o = .contract ∧ a = b ∧ a.pact.agreed.through e.atTime = true
  | _, _ => False

theorem selectTrack_iff (x e o keep now w) :
    selectTrack x e o keep now = some w ↔ PeriodFacts x e o keep now w := by
  cases now <;> cases o <;> cases w <;> simp [selectTrack,PeriodFacts]
  all_goals cases keep <;> simp [and_comm]



def inspect (m : Lens) (r : Rule) (g : LaterPapers.Ground) (e : Episode) : Moment :=
  match m, g with
  | .fromDelay, .withoutPact | .fromDelay, .supplementary => r.limit
  | _, _ => e.atTime

def active (m : Lens) (w : Track) (atLoss : Rule) : Bool :=
  match w, m, atLoss with
  | .released, _, _ => false
  | .kept, .atExpense, .agreed _ => false
  | _, _, _ => true

def Survives (m : Lens) (w : Track) (atLoss : Rule) : Prop :=
  w ≠ .released ∧ (w = .kept → m = .atExpense → ∀ a, atLoss ≠ .agreed a)

theorem active_iff (m w r) : active m w r = true ↔ Survives m w r := by
  cases w <;> cases m <;> cases r <;> simp [active,Survives]



def basisAt (x : Input) (e : Episode) (m : Lens) (atLoss : Snapshot) (w : Track)
    (g : LaterPapers.Ground) : Snapshot :=
  let r := w.rule x
  ⟨atLoss.duty,r,pending x atLoss.duty.right r (inspect m r g e)⟩

def assess (x : Input) (e : Episode) (m : Lens) (s : Snapshot) (w : Track) (g : LaterPapers.Ground) : Nat :=
  if active m w s.rule then amount (basisAt x e m s w g) e g else 0

def Failure (x : Input) (e : Episode) (m : Lens) (s : Snapshot) (w : Track) (g : LaterPapers.Ground) :=
  let r := w.rule x
  Survives m w s.rule ∧ r.limit.earlier e.atTime = true ∧
    ∃ p, p.id ∈ e.papers ∧ Needed x p ∧
      ¬ Handed x s.duty.right r (inspect m r g e) p

theorem failure_iff (x e m s w g) :
    Failure x e m s w g ↔ active m w s.rule = true ∧
      0 < omissions (basisAt x e m s w g) e ∧ (w.rule x).limit.earlier e.atTime = true := by
  have pos (ps : List Sheet) : 0 < ps.length ↔ ∃ p, p ∈ ps := by
    cases ps with
    | nil => simp
    | cons a as => exact ⟨fun _ => ⟨a,List.mem_cons_self ..⟩,fun _ => Nat.succ_pos _⟩
  rw [active_iff,omissions,pos,and_comm (a := ∃ p, _)]
  simp only [Failure,basisAt,List.mem_filter,decide_eq_true_eq,pending_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm

def Value (x : Input) (e : Episode) (m : Lens) (s : Snapshot) (w : Track) (g : LaterPapers.Ground)
    (n : Nat) :=
  (Failure x e m s w g → Price e g n) ∧ (¬ Failure x e m s w g → n = 0)

theorem assess_iff (x e m s w g n) :
    assess x e m s w g = n ↔ Value x e m s w g n := by
  unfold assess amount Papers.due Value
  rw [failure_iff]
  simp only [Option.getD_none]
  by_cases a : active m w s.rule = true
  · rw [if_pos a]
    change (if 0 < omissions (basisAt x e m s w g) e ∧
        (w.rule x).limit.earlier e.atTime = true then _ else _) = n ↔ _
    split
    · rename_i yes
      cases g <;> by_cases link : e.related = .yes <;>
        simp [a,yes,Price,fixedPart,link] <;> omega
    · rename_i no
      simp [a,no]
      exact eq_comm
  · simp [a]
    exact eq_comm

structure Finding where
  today : Snapshot
  atLoss : Snapshot
  period : Track
  ground : LaterPapers.Ground
  sum : Nat
  deriving Repr, DecidableEq



def examine (x : Input) (e : Episode) (o : Period) (k : Reading) : Option Finding :=
  (clock x x.b.cut).bind fun u =>
  (clock x e.atTime).bind fun s =>
  if address x e then
    (selectTrack x e o k.keepPast u.rule).bind fun w =>
    (branch k.silence e (w.rule x)).map fun g =>
      ⟨u,s,w,g,assess x e k.lens s w g⟩
  else none

def Admissible (x : Input) (e : Episode) (o : Period) (k : Reading) (f : Finding) :=
  At x x.b.cut f.today ∧ At x e.atTime f.atLoss ∧ Addressed x e ∧
  PeriodFacts x e o k.keepPast f.today.rule f.period ∧
  Source k.silence e (f.period.rule x) f.ground ∧
  Value x e k.lens f.atLoss f.period f.ground f.sum

theorem examine_iff (x e o k f) : examine x e o k = some f ↔ Admissible x e o k f := by
  unfold examine Admissible
  rw [Option.bind_eq_some,← clock_iff,← clock_iff,← address_iff,← selectTrack_iff,
      ← branch_iff,← assess_iff]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨s,hs,b⟩ := Option.bind_eq_some.mp h
    split at b
    · rename_i a
      obtain ⟨w,hw,l⟩ := Option.bind_eq_some.mp b
      obtain ⟨g,hg,rfl⟩ := Option.map_eq_some.mp l
      exact ⟨hu,hs,a,hw,hg,rfl⟩
    · cases b
  · cases f
    dsimp only
    rintro ⟨hu,hs,a,hw,hg,rfl⟩
    exact ⟨_,hu,Option.bind_eq_some.mpr ⟨_,hs,by rw [if_pos a,hw]; simp [Option.bind,hg]⟩⟩

theorem unresolved_iff (x e o k) :
    examine x e o k = none ↔ ¬ ∃ f, Admissible x e o k f := by
  simp only [← examine_iff]
  cases examine x e o k <;> simp

def Damages (g : LaterPapers.Ground) := g = .withoutPact ∨ g = .supplementary

theorem damages_iff (x e o k f) (positive : 0 < f.sum) (loss : Damages f.ground) :
    examine x e o k = some f ↔
    At x x.b.cut f.today ∧ At x e.atTime f.atLoss ∧ Addressed x e ∧
    PeriodFacts x e o k.keepPast f.today.rule f.period ∧
    Source k.silence e (f.period.rule x) f.ground ∧
    Failure x e k.lens f.atLoss f.period f.ground ∧
    e.related = .yes ∧ e.covered + f.sum = e.gross := by
  rw [examine_iff,Admissible]
  suffices h : Value x e k.lens f.atLoss f.period f.ground f.sum ↔
      Failure x e k.lens f.atLoss f.period f.ground ∧
      e.related = .yes ∧ e.covered + f.sum = e.gross by rw [h]
  by_cases b : Failure x e k.lens f.atLoss f.period f.ground
  · simp [Value,b]
    rcases loss with l|l <;> by_cases rel : e.related = .yes <;>
      simp [l,Price,rel] <;> omega
  · simp [Value,b,Nat.ne_of_gt positive]

theorem fixedAmount_iff (x e o k f u) (positive : 0 < f.sum) (fixed : f.ground = .fixed u) :
    examine x e o k = some f ↔
    At x x.b.cut f.today ∧ At x e.atTime f.atLoss ∧ Addressed x e ∧
    PeriodFacts x e o k.keepPast f.today.rule f.period ∧
    Source k.silence e (f.period.rule x) (.fixed u) ∧
    Failure x e k.lens f.atLoss f.period (.fixed u) ∧ f.sum = u := by
  rw [examine_iff,Admissible,fixed]
  by_cases b : Failure x e k.lens f.atLoss f.period (.fixed u) <;>
    simp [Value,b,Price,Nat.ne_of_gt positive]

theorem once (x e o k f) (h : examine x e o k = some f) (l : Damages f.ground) :
    f.sum ≤ e.gross - e.covered ∧ (0 < f.sum → e.covered + f.sum = e.gross) := by
  by_cases p : 0 < f.sum
  · have key := ((damages_iff _ _ _ _ _ p l).mp h).2.2.2.2.2.2.2
    omega
  · omega




def OriginalDelay (x : Input) (e : Episode) (s : Snapshot) :=
  x.ordinary.earlier e.atTime = true ∧
  ∃ p, p.id ∈ e.papers ∧ Needed x p ∧ ¬ Handed x s.duty.right (.usual x.ordinary) x.ordinary p

theorem originalDelay_iff (x : Input) (e : Episode) (s : Snapshot) :
    OriginalDelay x e s ↔
      ∃ p, p.id ∈ e.papers ∧ missed x s.duty.right (.usual x.ordinary) e.atTime p = true := by
  simp only [missed_iff,Rule.limit,OriginalDelay]
  constructor
  · rintro ⟨dt,p,i,b⟩
    exact ⟨p,i,dt,b⟩
  · rintro ⟨p,i,dt,b⟩
    exact ⟨dt,p,i,b⟩

theorem kept_iff (x e k u s a n) (pos : 0 < n) (m : k.lens = Lens.fromDelay)
    (live : u.rule = Rule.agreed a) :
    examine x e .original k = some ⟨u,s,.kept,.withoutPact,n⟩ ↔
    At x x.b.cut u ∧ At x e.atTime s ∧ Addressed x e ∧
    x.ordinary.earlier a.pact.agreed = true ∧ k.keepPast = .yes ∧
    OriginalDelay x e s ∧ e.related = .yes ∧ e.covered + n = e.gross := by
  rw [damages_iff x e .original k ⟨u,s,.kept,.withoutPact,n⟩ pos (.inl rfl)]
  simp [live,m,PeriodFacts,Source,Track.rule,Failure,Survives,inspect,OriginalDelay,Rule.limit,and_assoc]
  intros
  exact Or.inl (by assumption)

theorem ordinary_iff (x e k u s n) (pos : 0 < n) (m : k.lens = Lens.fromDelay)
    (absent : x.agreement = none) :
    examine x e .original k = some ⟨u,s,.ordinary,.withoutPact,n⟩ ↔
    At x x.b.cut u ∧ At x e.atTime s ∧ Addressed x e ∧
    OriginalDelay x e s ∧ e.related = .yes ∧ e.covered + n = e.gross := by
  rw [damages_iff x e .original k ⟨u,s,.ordinary,.withoutPact,n⟩ pos (.inl rfl)]
  apply and_congr_right
  intro now
  have live : u.rule = .usual x.ordinary := by
    have h := now.2.2.1
    cases eq : u.rule <;> simp [InForce,eq,absent] at h ⊢
    exact h.2.symm
  simp [live,m,PeriodFacts,Source,Track.rule,Failure,Survives,inspect,OriginalDelay,Rule.limit,and_assoc]
  intros
  exact Or.inl (by assumption)



theorem legacy (x : Input) (e : Episode) (k : Reading) (u s : Snapshot)
    (absent : x.agreement = none) (m : k.lens = .atExpense)
    (today : state x x.b.cut = some u) (thenAt : state x e.atTime = some s) :
    (examine x e .original k).map (fun f => (f.atLoss,f.ground,f.sum)) =
      claim x e k.silence := by
  have ru := ordinaryRule _ _ _ today absent
  have rs := ordinaryRule _ _ _ thenAt absent
  have rem := (remainder_iff ..).mpr ((state_iff ..).mp thenAt).2.2.2
  rw [rs] at rem
  have same (g : LaterPapers.Ground) : basisAt x e .atExpense s .ordinary g = s := by
    change Snapshot.mk s.duty (.usual x.ordinary) (pending x s.duty.right (.usual x.ordinary) e.atTime) = s
    rw [rem,← rs]
  simp only [examine,extendsState _ _ _ today,extendsState _ _ _ thenAt,Option.bind,
    ru,selectTrack,claim,thenAt,rs,Track.rule,m,assess,active,if_true,same]
  split <;> cases branch k.silence e (.usual x.ordinary) <;> rfl

def money (r : Finding) := (r.ground,r.sum)

theorem moneyForms (x : Input) (a : Term) (j : Key) (e : Episode) (o : Period)
    (k : Reading) (other : j ≠ a.pact.id) :
    (examine {x with agreement := some (inForm a (.separate j))} e o k).map money =
    (examine {x with agreement := some (inForm a .ownText)} e o k).map money := by
  unfold examine
  simp only [recastClock x a j _ other]
  cases clock {x with agreement := some (inForm a .ownText)} x.b.cut with
  | none => rfl
  | some u =>
    cases clock {x with agreement := some (inForm a .ownText)} e.atTime with
    | none => rfl
    | some s =>
      have sb {α β : Type} (w : α) (f : α → Option β) : (some w).bind f = f w := rfl
      have sm {α β : Type} (w : α) (f : α → β) : (some w).map f = some (f w) := rfl
      simp only [sb,sm,address]
      split
      · cases o <;> cases ru : u.rule <;>
          simp only [recast,ru,selectTrack,inForm,sb,sm]
        all_goals
          cases rs : s.rule <;>
            simp only [rs,sb,Option.map_map,Function.comp_def,money,assess,active,Track.rule,
              basisAt,branch,inForm]
          all_goals try rfl
          all_goals split <;> try rfl
          all_goals cases k.keepPast <;>
            simp only [sb,Option.map_map,Function.comp_def,money,assess,active,Track.rule,
              basisAt,branch,inForm] <;> try rfl
          all_goals cases k.lens <;> rfl
      · rfl




theorem afterCure_iff (x : Input) (e : Episode) (u s : Snapshot) (n : Nat)
    (absent : x.agreement = none) (pos : 0 < n) (k : Reading) :
    (examine x e .original {k with lens := .fromDelay} =
        some ⟨u,s,.ordinary,.withoutPact,n⟩ ∧
     examine x e .original {k with lens := .atExpense} =
        some ⟨u,s,.ordinary,.withoutPact,0⟩) ↔
    At x x.b.cut u ∧ At x e.atTime s ∧ Addressed x e ∧ OriginalDelay x e s ∧
    e.related = .yes ∧ e.covered + n = e.gross ∧
    ∀ p : Sheet, p.id ∈ e.papers → Needed x p →
      Handed x s.duty.right (.usual x.ordinary) e.atTime p := by
  rw [ordinary_iff x e {k with lens := .fromDelay} u s n pos rfl absent,examine_iff]
  constructor
  · rintro ⟨⟨a,b,c,d,h,v⟩,f⟩
    refine ⟨a,b,c,d,h,v,?_⟩
    intro p i r
    apply Classical.byContradiction
    intro missing
    have z := f.2.2.2.2.2.1 ⟨by simp [Survives],d.1,p,i,r,missing⟩
    change Price e .withoutPact 0 at z
    simp [Price,h] at z
    omega
  · rintro ⟨a,b,c,d,h,v,all⟩
    refine ⟨⟨a,b,c,d,h,v⟩,a,b,c,?_,Or.inl h,?_,fun _ => rfl⟩
    · have rule := a.2.2.1
      cases eq : u.rule <;> simp [PeriodFacts,InForce,eq,absent] at rule ⊢
    · rintro ⟨_,_,p,i,r,m⟩
      exact False.elim (m (all p i r))

end Dogma.Personal.PaperCure
