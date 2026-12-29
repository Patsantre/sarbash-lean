import Dogma.AnswerSeries




set_option autoImplicit false
namespace Dogma.Secondary.AnswerSeries
open Means Means.Instant Offset
open Means.Instant.Several (Outcome Remaining used)
open Means.Instant.Several.ExtraSource (Sheet Prepared)
open Means.Instant.SeparateActs
open AnswerTurn (Effect)

def version (i : Input) (q : Sheet) := EvidenceBook.atSheet (book i) q

structure Branch (p : Effect) (i : Input) (q : Sheet) (n : Nat) (s : Register.Ledger) : Prop where
  checked : Signed i
  extent : AnswerTurn.Extent p (packet i) n
  prepared : Prepared (book i).acts.file
  original : ∃ old, EvidenceBook.Branch (book i) q old s

variable {p : Effect} {i : Input} {q : Sheet} {n : Nat} {s : Register.Ledger}

theorem Branch.basis (h : Branch p i q n s) : ∃ old, Basis (version i q) old s := by
  obtain ⟨old,_,b⟩ := h.original
  exact ⟨old,b⟩

theorem Branch.sameMain (h : Branch p i q n s) :
    (version i q).file.main=i.story.facts.principal := by
  obtain ⟨_,m,_⟩ := h.original
  exact (Several.ExtraSource.roster_eq (i:=(book i).evidence) h.prepared m).2



theorem linked (h : Branch p i q n s) :
    i.cut.witness=some (AnswerTurn.transcript i.story i.cut) ∧
    i.cut.inventory.history.request=i.story.request ∧
    i.cut.inventory.demand=i.cut.demand ∧
    i.cut.inventory.posted=Register.through i.story.entries i.cut.demand.time ∧
    i.cut.demand.what.against=i.story.relation.additional ∧
    i.cut.demand.what.principalCall=i.story.request.uid ∧
    Path (version i q) {} i.cut.inventory.posted s ∧
    (∀ w ∈ (book i).acts.file.roster,
        Several.ExtraSource.ReadsBack w (Several.ExtraSource.pick q w)) := by
  obtain ⟨_,f,b⟩ := h.original
  have hd := b.verified.first
  have id := congrArg History.request hd
  exact ⟨(documents h.checked).1,id,b.verified.second,b.verified.postings,
    b.verified.link.2.2.1,b.verified.link.2.2.2.2.1,b.posted,
    Several.ExtraSource.sameChoice (i:=(book i).evidence) h.prepared f⟩

theorem Branch.gate (h : Branch p i q n s) :
    AnswerTurn.gate p (packet i)=n :=
  (AnswerTurn.extent_iff _ _ _ h.checked.1).mpr h.extent

theorem Branch.bounds (h : Branch p i q n s) :
    n ≤ (version i q).file.main.b.units ∧
    used (version i q).file s ≤ (version i q).file.main.b.units := by
  obtain ⟨_,b⟩ := h.basis
  obtain ⟨_,_,eq,_,_,_,_,_,_,_,_,addr,_,_⟩ := b.heard
  have le := AnswerTurn.gate_le p (packet i) h.checked.1
  rw [h.gate] at le
  have bound := ((addressed_iff ..).mp addr).2.2.2.2.2.1
  change (version i q).file.main.b = i.story.relation.debt at eq
  refine ⟨?_,(SeparateActs.bounds b).2⟩
  rw [eq]
  exact Nat.le_trans le bound



theorem switch (h : Branch .keep i q n s) :
    ∃ m, Branch .replace i q m s ∧ m ≤ n ∧
      ∀ v, let a := report v (version i q) n s
           let b := report v (version i q) m s
           b.cash=a.cash ∧ b.net=a.net ∧ b.left=a.left ∧ b.available=a.available := by
  let m := AnswerTurn.gate .replace (packet i)
  have k : Branch .replace i q m s :=
    ⟨h.checked,(AnswerTurn.extent_iff _ _ _ h.checked.1).mp rfl,h.prepared,h.original⟩
  refine ⟨m,k,?_,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
  rcases Nat.eq_zero_or_pos m with zero | pos
  · exact zero ▸ Nat.zero_le _
  apply (h.extent m pos).mpr
  obtain ⟨le,silent|⟨a,mem,u,t,b,l,_⟩⟩ := (k.extent m pos).mp (Nat.le_refl _)
  · exact ⟨le,.inl silent⟩
  · exact ⟨le,.inr ⟨a,mem,u,t,b,l,.inl rfl⟩⟩

theorem limits_iff (v : Means.Reading) (h : Branch p i q n s) (z : Nat) :
    (report v (version i q) n s).limits.allows z=true ↔
      ∃ x, Remaining (version i q).file n s x ∧
        min i.story.relation.bound (access v x (maximum (version i q) s))=z :=
  Several.fixedForm _ _ _ _ _ _ _ h.bounds.1 h.bounds.2




theorem blocked_iff (h : Branch p i q n s) :
    (∀ v z, (report v (version i q) n s).limits.allows z=true ↔ z=0) ↔
      Plan (version i q) s (min n (Register.room s (version i q).file.main)) := by
  let j := version i q
  let top := min n (Register.room s j.file.main)
  have liveTop : Remaining j.file n s top := (live _ _ _ 0 h.bounds.1 h.bounds.2).2
  rw [plan_iff]
  constructor
  · intro all
    obtain ⟨_,b⟩ := h.basis
    obtain ⟨_,_,_,_,_,_,_,_,_,_,est,_,_,_⟩ := b.heard
    have pos : 0<i.story.relation.bound :=
      est.2.2.2.2.2.1
    have k := (all .uncovered _).mp ((limits_iff _ h _).mpr ⟨top,liveTop,rfl⟩)
    change top ≤ maximum j s
    change min i.story.relation.bound (top - maximum j s)=0 at k
    omega
  · intro full v z
    constructor
    · exact allCovered v _ _ _ (maximum j s) 0 i.story.relation.bound z h.bounds.1
        h.bounds.2 (Nat.le_trans full (Nat.le_max_left ..))
    · rintro rfl
      refine (limits_iff _ h _).mpr ⟨top,liveTop,?_⟩
      rw [(endpoints v _ _).2.1 full]
      simp



def once (j : SeparateActs.Input) (s : Register.Ledger) (g : Several.Pool)
    (r : Several.Entry) : Nat :=
  min g.budget (min (Several.capacity j.file s r.way) (source j s r))

def AllowedOnce (j : SeparateActs.Input) (s : Register.Ledger) (g : Several.Pool)
    (r : Several.Entry) (z : Nat) : Prop :=
  z ≤ g.budget ∧ Several.Usable j.file s r.way z ∧
  match r.way with
  | .bank _ => True
  | .net d => z=0 ∨ permits (j.clause d.opposite.b.key) (s.offset d.opposite.b.key) z=true

theorem once_iff (j : SeparateActs.Input) (s : Register.Ledger) (g : Several.Pool)
    (r : Several.Entry) (z : Nat) :
    z ≤ once j s g r ↔ AllowedOnce j s g r z := by
  rw [once,Nat.le_min,Nat.le_min,AllowedOnce,Several.usable_iff]
  cases k : r.way with
  | bank b => simp [source,k]
  | net d =>
    have le := Instant.bounded j.file.law d j.file.time s (Several.version d)
    simp only [source,k,Several.capacity]
    cases j.clause d.opposite.b.key <;>
      simp only [allowance,permits,beq_iff_eq,decide_eq_true_eq,or_true,and_true] <;>
      repeat' first | omega | split

private theorem included {α : Type} (f : α → Nat) {x : α} {xs : List α} (m : x ∈ xs) :
    f x ≤ Several.sumBy f xs := by
  induction xs with
  | nil => cases m
  | cons a as ih =>
    rw [Several.sumBy]
    rcases List.mem_cons.mp m with rfl|mem
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih mem) (Nat.le_add_left ..)



theorem eitherWay (h : Branch p i q n s)
    (g : Several.Pool) (mg : g ∈ (version i q).file.inventory.pools)
    (r : Several.Entry) (mr : r ∈ g.rows)
    (full : AllowedOnce (version i q) s g r (Register.room s (version i q).file.main)) :
    ∀ v z, (report v (version i q) n s).limits.allows z=true ↔ z=0 := by
  apply (blocked_iff h).mpr
  rw [plan_iff,maximum,Nat.le_min]
  have hit := (once_iff ..).mpr full
  have gsum := included (source (version i q) s) mr
  have total := included (pool (version i q) s) mg
  rw [once] at hit
  rw [pool] at total
  omega

end Dogma.Secondary.AnswerSeries
