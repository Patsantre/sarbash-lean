import Dogma.Compound
set_option autoImplicit false
namespace Dogma.Interest.Compound
open Components




structure Portion where
  debt : Key
  bill : Key
  units : Nat
  original : Bond
  package : Nat
  deriving DecidableEq, Repr
abbrev Ticket := Item Portion

def total : List Ticket → Nat
  | [] => 0
  | e::es => e.what.units+total es
def earned (b : Bond) (d : Moment) (e : Ticket) :=
  e.deal==b.deal && e.what.debt==b.key && e.time.through d && decide (0<e.what.units)
def unique : List Ticket → Bool
  | [] => true
  | e::es => es.all (fun v => v.what.bill != e.what.bill) && unique es

theorem oneBill {xs : List Ticket} (h : unique xs=true) {a c} (x : a ∈ xs) (y : c ∈ xs)
    (same : a.what.bill=c.what.bill) : a=c := by
  induction xs with
  | nil => cases x
  | cons e es ih =>
    simp only [unique,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at h
    rcases List.mem_cons.mp x with rfl|i <;> rcases List.mem_cons.mp y with rfl|j
    · rfl
    · exact False.elim (h.1 _ j same.symm)
    · exact False.elim (h.1 _ i same)
    · exact ih h.2 i j



def linked (b : Bond) (s : Parts) (e : Ticket) :=
  e.what.original==b && decide (b.units≤s.capital) &&
    s.capital+s.charge==b.units+e.what.package

def validate (b : Bond) (d : Moment) (s : Parts) (xs : List Ticket) :=
  Trace.ordered xs && unique xs && xs.all (earned b d) && total xs==s.charge &&
    b.debtor != b.creditor && b.conduct == Mode.doAct && Foreign.money b.object &&
    b.basis==.agreement && decide (0<b.units) && xs.all (linked b s)

def move (v : View) (c : Contract) (ok : Bool) (b : Bond) (d : Moment)
    (s : Parts) (xs : List Ticket) (which : Key) :=
  if validate b d s xs then
    (xs.find? (fun e => e.what.bill==which)).bind fun e =>
      (addition v c ok s e.what.units).map fun u =>
        (u,xs.filter (fun j => j.what.bill != which))
  else none

theorem findBill (k : Key) (xs : List Ticket) (h : unique xs=true) (e : Ticket) :
    xs.find? (fun a => a.what.bill==k)=some e ↔ e ∈ xs ∧ e.what.bill=k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [unique,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at h
    by_cases eq : a.what.bill=k
    · simp [List.find?,eq]
      constructor
      · rintro rfl
        exact ⟨Or.inl rfl,eq⟩
      · rintro ⟨p,q⟩
        exact (p.resolve_right (fun he => h.1 _ he (q.trans eq.symm))).symm
    · have no : (a.what.bill==k)=false := Bool.eq_false_iff.mpr (fun h => eq (eq_of_beq h))
      simp [List.find?,no,ih h.2]
      exact fun p ea => False.elim (eq (ea ▸ p))

theorem move_iff (v c ok b d s xs k u ys) :
    move v c ok b d s xs k=some (u,ys) ↔
      validate b d s xs=true ∧ ∃ e ∈ xs, e.what.bill=k ∧
      Capitalized v c ok s e.what.units u ∧ xs.filter (fun j => j.what.bill != k)=ys := by
  by_cases h : validate b d s xs=true
  · have a : unique xs=true := by
      simp only [validate,Bool.and_eq_true,and_assoc] at h
      exact h.2.1
    simp [move,h,Option.bind_eq_some,Option.map_eq_some',findBill _ _ a,addition_iff,and_assoc]
    constructor
    · rintro ⟨e,m,p,_,q,rfl,z⟩
      exact ⟨e,m,p,q,z⟩
    · rintro ⟨e,m,p,q,z⟩
      exact ⟨e,m,p,_,q,rfl,z⟩
  · simp [move,h]

theorem removed (v c ok b d s xs k u ys) (h : move v c ok b d s xs k=some (u,ys)) :
    (∀ e ∈ ys, e.what.bill≠k) ∧
      ∀ v' c' ok' b' d', move v' c' ok' b' d' u ys k=none := by
  obtain ⟨_,_,_,_,_,rfl⟩ := (move_iff ..).mp h
  have no : ∀ e ∈ xs.filter (fun j => j.what.bill != k), e.what.bill≠k := by
    simp [List.mem_filter]
  refine ⟨no,?_⟩
  intro v' c' ok' b' d'
  cases p : move v' c' ok' b' d' u (xs.filter (fun j => j.what.bill != k)) k with
  | none => rfl
  | some z =>
    cases z
    obtain ⟨_,e,mem,id,_⟩ := (move_iff ..).mp p
    exact False.elim (no _ mem id)

theorem left (xs : List Ticket) (one : unique xs=true) (e : Ticket) (mem : e ∈ xs) :
    total (xs.filter (fun j => j.what.bill != e.what.bill))+e.what.units=total xs := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    simp only [unique,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at one
    rcases List.mem_cons.mp mem with rfl|i
    · have all : xs.filter (fun j => j.what.bill != e.what.bill)=xs := by
        have each := one.1
        clear ih mem one
        induction xs with
        | nil => rfl
        | cons b bs tail =>
          have good : (b.what.bill != e.what.bill)=true := (bne_iff_ne ..).mpr (each b (.head _))
          have rest := tail (fun j hj => each j (.tail b hj))
          simp [List.filter,good,rest]
      simp [List.filter,all,total,Nat.add_comm]
    · have dif : (a.what.bill != e.what.bill)=true := (bne_iff_ne ..).mpr (one.1 e i).symm
      simp only [List.filter,dif,if_true,total]
      have := ih one.2 i
      omega

theorem chargeRemaining (v c ok b d s xs k u ys) (h : move v c ok b d s xs k=some (u,ys)) :
    total ys=u.charge ∧ u.capital+u.charge=s.capital+s.charge := by
  obtain ⟨a,e,mem,rfl,q,rfl⟩ := (move_iff ..).mp h
  simp only [validate,Bool.and_eq_true,beq_iff_eq,and_assoc] at a
  obtain ⟨_,o,_,z,_⟩ := a
  obtain ⟨_,_,_,_,_,j,n⟩ := q
  have := left xs o e mem
  omega

theorem contractual (b d s xs) (ok : validate b d s xs=true) :
    b.basis=.agreement ∧ 0<b.units := by
  simp only [validate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨_,_,_,_,_,_,_,g,p,_⟩ := ok
  exact ⟨g,p⟩

theorem registered (b d s xs) (ok : validate b d s xs=true) (e : Ticket) (he : e ∈ xs) :
    e.what.original=b ∧ b.units≤s.capital ∧ total xs=s.charge ∧
    s.capital+s.charge=b.units+e.what.package := by
  simp only [validate,Bool.and_eq_true,beq_iff_eq,and_assoc,List.all_eq_true] at ok
  obtain ⟨_,_,_,money,_,_,_,_,_,bound⟩ := ok
  have h := bound e he
  simp [linked,and_assoc] at h
  exact ⟨h.1,h.2.1,money,h.2.2⟩

theorem tied (b d s xs b' d' s')
    (a : validate b d s xs=true) (c : validate b' d' s' xs=true) (e : Ticket) (h : e ∈ xs) :
    b=b' ∧ s.capital=s'.capital ∧ s.charge=s'.charge := by
  obtain ⟨eq,_,x,z⟩ := registered _ _ _ _ a e h
  obtain ⟨eq',_,y,w⟩ := registered _ _ _ _ c e h
  have sb := eq.symm.trans eq'
  rw [←sb] at w
  exact ⟨sb,by omega,by omega⟩

def opening (b d s xs) := validate b d s xs && s.capital==b.units

theorem newPackage (b d s xs) (ok : opening b d s xs=true) (e : Ticket) (he : e ∈ xs) :
    e.what.original=b ∧ e.what.package=total xs ∧ s.capital=b.units := by
  simp only [opening,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨q,_,u,w⟩ := registered _ _ _ _ ok.1 e he
  exact ⟨q,by omega,ok.2⟩

theorem survives (v c ok b d s xs k u ys) (h : move v c ok b d s xs k=some (u,ys)) :
    ∀ e ∈ ys, linked b u e=true := by
  obtain ⟨p,_,_,_,cond,rfl⟩ := (move_iff ..).mp h
  intro e he
  obtain ⟨a,l,_,z⟩ := registered _ _ _ _ p e (List.mem_filter.mp he).1
  obtain ⟨_,_,_,_,_,n,m⟩ := cond
  simp [linked,a]
  omega

def one : Ticket := ⟨1,17,⟨3,0⟩,⟨17,41,5,Amount.loan 100,10⟩⟩
def two : Ticket := ⟨2,17,⟨4,0⟩,⟨17,42,5,Amount.loan 100,10⟩⟩
theorem tranches :
    let m := move .contract commercial true (Amount.loan 100) ⟨5,0⟩
    m accrued [one,two] 41=some (⟨0,5,105,0⟩,[two]) ∧
    m accrued [one,{two with what:=one.what}] 41=none ∧
    m accrued [one,{two with what:={two.what with debt:=18}}] 41=none ∧
    m accrued [one,{two with time:=⟨5,1⟩}] 41=none ∧
    m ⟨0,5,105,0⟩ [two] 41=none ∧ m ⟨0,5,105,0⟩ [two] 42=some (⟨0,0,110,0⟩,[]) := by
  repeat' first | apply And.intro | rfl
theorem swapped :
    let tryIt := fun b s => move .contract commercial true b ⟨5,0⟩ s [one,two] 41
    opening (Amount.loan 100) ⟨5,0⟩ accrued [one,two]=true ∧
    tryIt (Amount.loan 100) {accrued with capital:=500}=none ∧
    tryIt (Amount.loan 500) {accrued with capital:=500}=none ∧
    tryIt {Amount.loan 100 with creditor:=77} accrued=none ∧
    tryIt {Amount.loan 100 with debtor:=77} accrued=none ∧
    tryIt {Amount.loan 100 with object:=.money 9} accrued=none ∧
    tryIt {Amount.loan 100 with source:=77} accrued=none ∧
    opening (Amount.loan 100) ⟨5,0⟩ ⟨0,5,105,0⟩ [two]=false ∧
    validate (Amount.loan 100) ⟨5,0⟩ ⟨0,5,100,0⟩ [two]=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Interest.Compound
