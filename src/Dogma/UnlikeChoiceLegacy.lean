import Dogma.UnlikeChoiceRights



set_option autoImplicit false
namespace Dogma.UnlikeChoice
open Alternative MixedElection MixedElection.History
variable (h : History)

theorem oldReady : Both.Ready h ↔ Ready h ∧ ∀ a ∈ h.old.acts, a.mode = .doAct := by
  constructor
  · rintro ⟨⟨a,b,c,d,e,f,g,j,k⟩,l,m,n⟩
    refine ⟨?_,c⟩
    intro i
    cases i
    · exact a
    · exact b
    · exact ⟨d,e⟩
    · exact fun _ => f
    · exact g
    · exact j
    · exact k
    · exact l
    · exact m
    · exact n
  · rintro ⟨g,c⟩
    have t : h.old.fromTime.through h.m.date = true ∧ h.m.date.through h.t = true := g .period
    exact ⟨⟨g .original,g .successor,c,t.1,t.2,title h g,g .order,g .entries,g .notices⟩,
      g .coincidence,g .crossing,g .receipt⟩

theorem previous :
    Both.pairs h = (if h.old.acts.all (fun a => a.mode == .doAct) then pairs h else []) ∧
    Both.common h = (if h.old.acts.all (fun a => a.mode == .doAct) then common h else none) := by
  have m : h.old.acts.all (fun a => a.mode == .doAct) = true ↔
      ∀ a ∈ h.old.acts, a.mode = .doAct := by simp [List.all_eq_true]
  by_cases g : Ready h <;> by_cases a : ∀ i ∈ h.old.acts, i.mode = .doAct <;>
    simp [Both.pairs,Both.common,pairs,common,run,Both.strict_iff,oldReady,clear_iff,m,g,a] <;> split <;> simp_all

theorem oldEmpty (a : Act) (i : a ∈ h.old.acts) (ban : a.mode = .abstain) :
    Both.pairs h = [] ∧ Both.common h = none := by
  have bad : h.old.acts.all (fun a => a.mode == .doAct) ≠ true := by
    intro w
    have yes := (List.all_eq_true ..).mp w a i
    simp [ban] at yes
  rw [(previous h).1,(previous h).2,if_neg bad,if_neg bad]
  exact ⟨rfl,rfl⟩


def Separated := ∀ x ∈ h.xs, x.deal = h.old.deal → x.what.debt = h.old.debt →
  x.time ≠ h.m.date

private theorem aside (xs : List Event) (a b p : Event → Bool)
    (j : ∀ x ∈ xs, p x = true → a x = b x) :
    (xs.filter a).find? p = (xs.filter b).find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have q := ih (fun y i => j y (List.mem_cons_of_mem _ i))
    cases e : p x with
    | true => cases k : b x <;> simp [List.filter,j x (by simp) e,List.find?,e,q,k]
    | false => cases k : a x <;> cases l : b x <;> simp [List.filter,List.find?,k,l,q,e]

theorem sameFinding (o) (g : Ready h) (apart : Separated h) :
    Both.finding h o = h.finding := by
  have l : Both.first h o = h.left.find? (can h.v h.old h.m.date) := by
    apply aside
    intro x i e
    have a := (can_iff ..).mp e
    simp [Both.prior,apart x i a.1 a.2.1]
  have r : Both.second h o = h.right.find? h.candidate := by
    apply aside
    intro x i e
    rcases (h.candidate_iff x).mp e with a | ⟨_,_,a⟩ <;>
      simp [Both.later,apart x i a.1 a.2.1]
  have same : Both.pick h o = h.pick := by rw [Both.pick,l,r]; rfl
  rw [Both.finding,same,History.finding]
  cases k : h.pick with
  | none => rfl
  | some x =>
    have c := (h.picked_iff x (g .order)).mp k
    have ne : x.time ≠ h.m.date := by
      rcases h.period x c with d|d <;> intro e <;> simp [e,Moment.earlier] at d
    have who : Both.who h o x = h.actor x := by
      simp [Both.who,Both.source,Both.prior,ne,History.actor,History.side]
    simp only [who]

theorem sameAnswer (g : Ready h) (apart : Separated h) :
    common h = some h.finding.forOld := by
  simp [common,run,clear_iff,g,sameFinding h _ g apart]

private theorem clean (n : Nat) (g : Ready h) (a : Separated h) (d : h.OrdinaryAddress) :
    Transfer.Ready (file h.f n) h.t h.xs := by
  obtain ⟨_,u⟩ := show h.old.fromTime.through h.m.date = true ∧ h.m.date.through h.t = true
    from g .period
  constructor
  · simp only [Transfer.clean,Bool.and_eq_true,List.all_eq_true,bne_iff_ne]
    refine ⟨⟨⟨u,(suitable_iff ..).mpr (g .successor)⟩,(Trace.ordered_iff ..).mpr (g .order)⟩,?_⟩
    intro x i
    have row := g .entries x i
    exact ⟨⟨row.1,row.2.1⟩,row.2.2.1⟩
  constructor
  · rw [Transfer.pending,Bool.eq_false_iff,Ne,List.any_eq_true]
    rintro ⟨x,i,w⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at w
    exact a x i w.1.1 w.1.2 w.2
  · rw [Bool.eq_false_iff,Ne,List.any_eq_true]
    rintro ⟨x,i,w⟩
    rw [h.disputed n x,Bool.or_eq_true,former_iff] at w
    exact w.elim (g .crossing x i) (d x i)

private theorem states (g : Ready h) :
    Well h.old h.m.date h.left ∧ Well h.now h.t h.right := by
  have times : h.old.fromTime.through h.m.date = true ∧ h.m.date.through h.t = true := g .period
  have k (p : Event → Bool) : (h.xs.filter p).all coherent = true :=
    (List.all_eq_true ..).mpr fun x i => (g .entries x (List.mem_filter.mp i).1).2.1
  exact ⟨⟨g .original,times.1,Trace.ordered_subset (g .order) _,k _⟩,
    ⟨g .successor,Moment.inclusive times.1 times.2,Trace.ordered_subset (g .order) _,k _⟩⟩

theorem passes_iff (n : Nat) (g : Ready h) (a : Act) (i : a ∈ h.old.acts) :
    Transfer.passes (file h.f n) a = true ↔ a.units = n :=
  ⟨fun e => ((Transfer.complete ..).mp e).1,fun e => by
    rw [projection _ _ _ e]
    exact (List.all_eq_true ..).mp (fullTitle h g) _ i⟩



theorem newSide (g : Ready h) (d : h.OrdinaryAddress) (u : h.Unfixed) :
    (result h.v h.now h.t h.right).map Transfer.Answer.afterTransfer =
    some h.finding.forOld := by
  obtain ⟨a,b,c,q⟩ := (states h g).2
  obtain ⟨f,r⟩ := h.sameAfter d
  rw [History.finding,History.pick,h.unchosen.mpr u,result,state]
  simp only [(suitable_iff ..).mpr a,b,(Trace.ordered_iff ..).mpr c,q,f,
    Bool.and_self,if_true]
  cases e : h.right.find? (can h.v h.now h.t) with
  | none => rfl
  | some x =>
    have mem := ((first_iff _ _ _ _ _ c).mp e).1
    have unpaid : h.xs.any (satisfies h.old x h.m.date) = false :=
      Bool.eq_false_iff.mpr (mt (h.before_iff x).mp (h.noEarlier x mem))
    simp only [unpaid,Bool.false_eq_true,if_false,History.balance,r]
    cases h.right.any (satisfies h.now x h.t) <;> rfl

theorem oldQuantity (n : Nat) (g : Ready h) (a : Separated h) (d : h.OrdinaryAddress) :
    (Transfer.review h.v (file h.f n) h.t h.xs = common h ↔ h.Fits n) ∧
    (Transfer.review h.v (file h.f n) h.t h.xs = none ↔ ¬ h.Fits n) := by
  have ok := clean h n g a d
  have w := (states h g).1
  rw [sameAnswer h g a]
  cases e : h.left.find? (can h.v h.old h.m.date) with
  | none =>
    have u := h.unchosen.mp e
    have st : state h.v (file h.f n).c (file h.f n).move.date
        (Transfer.prior (file h.f n) h.xs) =
        some (.free (beforeChoice h.v.reading h.old h.m.date)) :=
      (free_iff ..).mpr ⟨w,u,rfl⟩
    have fit : (file h.f n).c.acts.all (Transfer.passes (file h.f n)) = true ↔ h.Fits n := by
      rw [List.all_eq_true]
      exact ⟨fun all => ⟨fun _ i m => (passes_iff h n g i m).mp (all i m),
        fun x p => False.elim (u x p.1 p.2.1)⟩,
        fun k i m => (passes_iff h n g i m).mpr (k.1 u i m)⟩
    have next : (result h.v (Transfer.next (file h.f n)) h.t
        (Transfer.later (file h.f n) h.xs)).map Transfer.Answer.afterTransfer =
        some h.finding.forOld := newSide h g d u
    simp only [Transfer.review,ok.1,ok.2.1,ok.2.2,st,next,Bool.not_true,
      Bool.false_eq_true,if_false,←fit]
    cases (file h.f n).c.acts.all (Transfer.passes (file h.f n)) <;> simp
  | some x =>
    have p : h.Prior x := (first_iff _ _ _ _ _ w.2.2.1).mp e
    have pick := (h.picked_iff x (g .order)).mpr (Or.inl p)
    have fit : h.Fits n ↔ (¬h.PaidBefore x → Transfer.passes (file h.f n) x.what.act = true) := by
      rw [passes_iff h n g _ (h.actual x (Or.inl p)).2.1]
      refine ⟨fun k => k.2 x p, fun k => ⟨fun u => False.elim (u x p.1 p.2.1),?_⟩⟩
      intro y l
      rw [single _ _ _ _ _ _ l p w.2.2.1]
      exact k
    have right : h.right.any (h.settles x) =
        (Transfer.later (file h.f n) h.xs).any (satisfies (Transfer.next (file h.f n)) x h.t) :=
      (h.sameAfter d).2 x
    have old : h.xs.any (satisfies (file h.f n).c x (file h.f n).move.date) =
        h.xs.any (satisfies h.old x h.m.date) := rfl
    rw [Transfer.fixed _ _ _ _ x ok w p,fit,←h.before_iff,History.finding,pick]
    simp only [Transfer.retained,History.balance,old,right]
    cases h.xs.any (satisfies h.old x h.m.date) <;>
      cases Transfer.passes (file h.f n) x.what.act <;>
      cases (Transfer.later (file h.f n) h.xs).any
        (satisfies (Transfer.next (file h.f n)) x h.t) <;>
      simp [-List.any_eq_true,Finding.forOld] <;> rfl

theorem impossible (n : Nat) (g : Ready h) (a : Separated h) (d : h.OrdinaryAddress)
    (u : h.Unfixed) (i j : Act) (mi : i ∈ h.old.acts) (mj : j ∈ h.old.acts)
    (ne : i.units ≠ j.units) :
    Transfer.review h.v (file h.f n) h.t h.xs = none :=
  (oldQuantity h n g a d).2.mpr fun k => ne ((k.1 u i mi).trans (k.1 u j mj).symm)



theorem priorChoice (g : Ready h) (a : Separated h) (d : h.OrdinaryAddress)
    (x : Event) (p : h.Prior x) :
    Transfer.review h.v (file h.f x.what.act.units) h.t h.xs = common h := by
  apply (oldQuantity h _ g a d).1.mpr
  refine ⟨fun u => False.elim (u x p.1 p.2.1),fun y l _ => ?_⟩
  rw [single _ _ _ _ _ _ l p (states h g).1.2.2.1]

end Dogma.UnlikeChoice
