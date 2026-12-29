import Dogma.LateMoneyEntry
set_option autoImplicit false
namespace Dogma.Redress.Release.JointAnswer





structure Pair where
  act : Accepted.Result
  paymentReleases : Bool
  deriving Repr, DecidableEq

def Pair.explained (p : Pair) : Option Explanation :=
  if p.act.original = .noConclusion then none
  else some (reason (p.act.original = .ended) p.paymentReleases)

def Pair.obligation (p : Pair) :=
  if p.paymentReleases then Accepted.State.ended else p.act.original

def alternatives (v : Accepted.View) (s : Terms) (f : Accepted.File) (t : Moment) :=
  if check (some s) f t = .ok then
    (Accepted.answers v f t).bind fun a => (fromMoney s f).options.map (Pair.mk a)
  else []

def Coherent (v : Accepted.View) (s : Terms) (f : Accepted.File) (t : Moment) (p : Pair) :=
  Admitted s f t ∧ Accepted.Lawful v f t p.act ∧
    ∃ e, s.scope.allows e = true ∧
      (p.paymentReleases = true ↔ s.rule = .replace ∧ Settled s f ∧ e = true)

theorem paired_iff (v s f t p) :
    p ∈ alternatives v s f t ↔ Coherent v s f t p := by
  unfold alternatives
  split
  · next h =>
    have q := (check_iff ..).mp h
    rw [Joint.collect]
    constructor
    · rintro ⟨a,m,n⟩
      obtain ⟨b,j,rfl⟩ := List.mem_map.mp n
      exact ⟨q,(Accepted.answer_iff ..).mp m,
        (cause s f t q.1 b).mp ((Evidence.option_iff ..).mp j)⟩
    · rintro ⟨_,m,n⟩
      exact ⟨p.act,(Accepted.answer_iff ..).mpr m,List.mem_map.mpr
        ⟨p.paymentReleases,(Evidence.option_iff ..).mpr ((cause s f t q.1 _).mpr n),rfl⟩⟩
  · next h => simp [Coherent,← check_iff,h]

private theorem possible (e : Evidence) (h : e ≠ .conflict) : ∃ a, e.allows a = true := by
  cases e <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction

theorem lifts (v s f t z) (h : Admitted s f t) (m : z ∈ Accepted.answers v f t) :
    ∃ p ∈ alternatives v s f t, p.act = z := by
  obtain ⟨e,w⟩ := possible _ h.2.2.2.2.1
  have u := (versions .both .distinct (accountFile s f) f.decision.time (intoLedger f)
    (ordinary (accountFile s f).arrangement (accountFile s f).incident (accountFile s f).main &&
      whole .both .distinct (book s f) && e)).mpr ⟨permitted s f t h.1,e,w,rfl⟩
  unfold alternatives
  rw [if_pos ((check_iff ..).mpr h)]
  exact ⟨_,Joint.collect.mpr ⟨z,m,List.mem_map.mpr ⟨_,(Evidence.option_iff ..).mpr u,rfl⟩⟩,rfl⟩

theorem complete (v s f t) :
    (∃ p, p ∈ alternatives v s f t) ↔ Admitted s f t := by
  constructor
  · rintro ⟨p,m⟩
    exact ((paired_iff ..).mp m).1
  · intro h
    obtain ⟨a,y⟩ := possible _ h.2.2.2.2.2
    have q : Accepted.consequence v f a ∈ Accepted.answers v f t := by
      rw [Accepted.answers,if_pos ((Accepted.entered_iff ..).mpr h.1)]
      exact List.mem_map.mpr ⟨a,(Evidence.option_iff ..).mpr y,rfl⟩
    obtain ⟨p,m,_⟩ := lifts v s f t _ h q
    exact ⟨p,m⟩

theorem original (v s f t p) (m : p ∈ alternatives v s f t) (u : s.rule = .usual) :
    p.paymentReleases = false ∧ p.obligation = p.act.original ∧
      f.decision.what.finalReceipt.allows p.act.finalReceipt = true ∧
      p.act ∈ Accepted.answers v f t := by
  obtain ⟨_,q,e,_,d⟩ := (paired_iff ..).mp m
  have neg : p.paymentReleases = false := Bool.eq_false_iff.mpr (fun h => by
    have k := (d.mp h).1
    simp [u] at k)
  exact ⟨neg,by simp [Pair.obligation,neg],q.2.1,(Accepted.answer_iff ..).mpr q⟩

structure Report where
  status : Check
  figures : Option Ledger
  money : Option Evidence
  cases : List Pair
  deriving Repr, DecidableEq

def study (v : Accepted.View) (input : Option Terms) (f : Accepted.File) (t : Moment) : Report :=
  match input with
  | none => ⟨check none f t,none,none,[]⟩
  | some s =>
    if check input f t = .ok then
      ⟨.ok,some (book s f),some (fromMoney s f),alternatives v s f t⟩
    else ⟨check input f t,none,none,[]⟩

theorem exposed (v s f t) : (study v (some s) f t).cases = alternatives v s f t := by
  simp only [study]
  split
  · rfl
  · next g => simp [alternatives,g]

theorem study_iff (v s f t p) :
    p ∈ (study v (some s) f t).cases ↔ Coherent v s f t p := by
  rw [exposed,paired_iff]

theorem feeAnswer (v s f t) (h : Admitted s f t) (u : s.rule = .usual) :
    (study v (some s) f t).money = some .no ∧
      (study v (some s) f t).figures = some ⟨s.penalty,s.damages,
        Accepted.total (Accepted.parts f f.decision.time .penalty),
        Accepted.total (Accepted.parts f f.decision.time .damages)⟩ := by
  have g := usual s f t h.1 (by simp [u]) h.2.2.2.2.1
  simp [study,(check_iff ..).mpr h,g,exactMoney]

theorem delayed (v s f t p) (m : p ∈ (study v (some s) f t).cases)
    (u : s.rule = .usual) (clean : f.faulty = false) (a : p.act.finalReceipt = true)
    (q : v ≠ .quotation) :
    p.act.late = true ∧ p.obligation = .ended ∧ p.explained = some .acceptance := by
  have h := (study_iff ..).mp m
  have k := original v s f t p (by rwa [← exposed]) u
  have d := h.1.2.2.1.resolve_right (by simp [clean])
  have e : p.act.original = .ended := h.2.1.2.2.1.mpr
    ⟨h.1.2.1,a,by cases v <;> simp_all⟩
  exact ⟨h.2.1.2.2.2.2.1.trans d,k.2.1.trans e,by simp [Pair.explained,e,k.1,reason]⟩

end Dogma.Redress.Release.JointAnswer
