import Dogma.Instalments



set_option autoImplicit false
namespace Dogma.Instalments.Schedule

inductive Mode where | overall | separate
  deriving Repr, DecidableEq
inductive Source where | housing (unit rent : Nat) | service (kind : Nat)
  deriving Repr, DecidableEq
structure File where
  debt : Bond
  source : Source
  start : Nat
  parts : List Nat
  deriving Repr, DecidableEq

def source : Source → Basis
  | .housing .. => .law
  | .service .. => .nature

def amount : List Nat → Nat
  | [] => 0
  | x::xs => x+amount xs

def applies (f : File) :=
  f.debt.conduct==Dogma.Mode.doAct && f.debt.basis==Dogma.Ground.agreement && f.debt.creditor != f.debt.debtor &&
  decide (2≤f.parts.length) && f.parts.all (fun x => decide (0<x)) &&
  f.debt.units==amount f.parts &&
  match f.source with
  | .housing k rent => f.debt.object==Object.money k && f.parts.all (·==rent)
  | .service k => f.debt.object==Object.service k

def targets (f : File) (v : Mode) (i n : Nat) (tail : List Nat) :=
  match v with
  | .overall => {f.debt with units:=n+amount tail}
  | .separate => {f.debt with key:=f.debt.key+1+i,units:=n}

def policy (f : File) (i n : Nat) : Policy :=
  ⟨true,false,false,[⟨source f.source,f.debt.key,some (f.start+i),some n⟩],
    .paragraph,.ordinary⟩

def step (f : File) (v : Mode) (i n : Nat) (tail : List Nat) (e : Item Delivery) :=
  (targets f v i n tail).direct e && e.time.day==f.start+i && e.what.units==n

def due (f : File) (v : Mode) (i n : Nat) (tail : List Nat) (e : Item Delivery) :=
  mustTake (policy f i n) (targets f v i n tail) e

theorem matchesSlot (f v i n tail e) :
    step f v i n tail e=true ↔
      Qualifies (targets f v i n tail) e ∧ e.time.day=f.start+i ∧ e.what.units=n := by
  simp [step,direct_iff,and_assoc]

theorem required (f v i n tail e) (ok : step f v i n tail e=true) :
    due f v i n tail e=true := by
  obtain ⟨q,t,z⟩ := (matchesSlot ..).mp ok
  apply (must_iff ..).mpr
  cases v with
  | separate => exact .inl ⟨q,z⟩
  | overall =>
    by_cases h : amount tail=0
    · exact .inl ⟨q,by simp [targets,z,h]⟩
    refine Or.inr ⟨⟨q,?_,rfl,rfl⟩,.inl ⟨_,List.mem_cons_self ..,Or.inr ?_,?_⟩⟩
    · change e.what.units<n+amount tail
      omega
    · cases k : f.source <;> simp [policy,k,source]
    · exact ⟨q.2.1.symm,Or.inr (congrArg some t.symm),Or.inr (congrArg some z.symm)⟩

theorem noOverlap (f i n tail e) (h : step f .overall i n tail e=true) :
    step f .separate i n tail e=false := by
  have x := ((matchesSlot ..).mp h).1.2.1
  rw [←Bool.not_eq_true,matchesSlot]
  intro z
  have y := z.1.2.1
  have k : f.debt.key=f.debt.key+1+i := x.symm.trans y
  exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ i))) k

def advance (f : File) (v : Mode) (i : Nat) :
    List Nat → List (Item Delivery) → Option (List Nat)
  | ns, [] => some ns
  | [], _::_ => none
  | n::ns, e::es => if step f v i n ns e then advance f v (i+1) ns es else none

inductive Valid (f : File) (v : Mode) :
    Nat → List Nat → List (Item Delivery) → List Nat → Prop
  | done (i ns) : Valid f v i ns [] ns
  | next {i n ns e es rest}
    (h : Qualifies (targets f v i n ns) e) (time : e.time.day=f.start+i) (amt : e.what.units=n)
    (more : Valid f v (i+1) ns es rest) : Valid f v i (n::ns) (e::es) rest

theorem history (f v i ns es rest) :
    advance f v i ns es=some rest ↔ Valid f v i ns es rest := by
  constructor
  · induction es generalizing i ns with
    | nil => simp [advance]; rintro rfl; exact .done ..
    | cons e es ih =>
      cases ns with
      | nil => simp [advance]
      | cons n ns =>
        rw [advance];split
        · next h =>
          obtain ⟨a,k,c⟩ := (matchesSlot ..).mp h
          exact fun ok => .next a k c (ih _ _ ok)
        · simp
  · intro h
    induction h with
    | done => simp [advance]
    | next a k c _ ih => simp [advance,(matchesSlot ..).mpr ⟨a,k,c⟩,ih]

def process (f : File) (v : Mode) (es : List (Item Delivery)) :=
  if applies f && Trace.ordered es then advance f v 0 f.parts es else none
theorem result (f v es rest) : process f v es=some rest ↔
    applies f=true ∧ Trace.Admissible es ∧ Valid f v 0 f.parts es rest := by
  unfold process
  rw [←Trace.ordered_iff,←history]
  cases applies f <;> cases Trace.ordered es <;> simp

theorem account (f v es rest) (h : process f v es=some rest) :
    amount (es.map (fun e => e.what.units)) + amount rest=f.debt.units := by
  obtain ⟨a,_,k⟩ := (result ..).mp h
  have b : ∀ i ns xs rs, Valid f v i ns xs rs →
      amount (xs.map (fun e => e.what.units)) + amount rs=amount ns := by
    intro i ns xs rs r
    induction r with
    | done => simp [amount]
    | next _ _ u _ ih => simp [amount,u,Nat.add_assoc,ih]
  simp only [applies,Bool.and_eq_true,beq_iff_eq] at a
  exact (b _ _ _ _ k).trans a.1.2.symm
end Dogma.Instalments.Schedule
