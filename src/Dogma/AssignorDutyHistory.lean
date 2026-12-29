import Dogma.AssignorDuty
set_option autoImplicit false
namespace Dogma.Cession.AssignorDuty
open Warranty Warranty.Behaviour



def recorded (m : Move) (t v : Moment) (x : EvidenceOfAction) :=
  concerns m (act x) && m.date.through t && t.through v &&
  x.time.through t && x.time.through x.established && x.established.through v

def sample (m : Move) (t v : Moment) (xs : List EvidenceOfAction) :=
  (xs.filter (recorded m t v)).map act

theorem recorded_iff (m t v x) : recorded m t v x = true ↔
    Own m (act x) ∧ m.date.through t = true ∧ t.through v = true ∧
    x.time.through t = true ∧ x.time.through x.established = true ∧
    x.established.through v = true := by
  simp [recorded,own_iff,and_assoc]

def hits (a : Sale) (rs : List Risk) (t v : Moment) (xs : List EvidenceOfAction) :=
  xs.filter fun x => recorded a.move t v x && fault a rs t (act x)

theorem hits_iff (a rs t v xs x) : x ∈ hits a rs t v xs ↔
    Active a t ∧ ∃ r ∈ rs, x ∈ possible a.move r xs t v := by
  simp only [hits,List.mem_filter,Bool.and_eq_true,recorded_iff,fault_iff,evidence]
  constructor
  · rintro ⟨i,⟨⟨id,d,k,b,z⟩,m,c,l,w,n⟩,h,_,_,r,j,e,f⟩
    exact ⟨h,r,j,i,e,id,d,k,f,b,z,m,c,l,w,n⟩
  · rintro ⟨h,r,j,i,e,id,d,k,f,b,z,m,c,l,w,n⟩
    exact ⟨i,⟨⟨id,d,k,b,z⟩,m,c,l,w,n⟩,h,l,⟨id,d,k,b,z⟩,r,j,e,f⟩

theorem legacy {a t} (h : Active a t) (r xs v) :
    hits a [r] t v xs = possible a.move r xs t v := by
  have same : (fun x => recorded a.move t v x && fault a [r] t (act x)) =
      (fun x => applies a.move r x t v) := by
    funext x
    have b := hits_iff a [r] t v [x] x
    apply Bool.eq_iff_iff.mpr
    simpa [hits,possible,List.mem_filter,h] using b
  unfold hits possible
  rw [same]



theorem legacy_iff (a t r xs v) :
    hits a [r] t v xs = possible a.move r xs t v ↔
    Active a t ∨ possible a.move r xs t v = [] := by
  by_cases h : Active a t
  · exact ⟨fun _ => .inl h,fun _ => legacy h _ _ _⟩
  have nil : hits a [r] t v xs = [] := by
    cases p : hits a [r] t v xs with
    | nil => rfl
    | cons x ys =>
      have i : x ∈ hits a [r] t v xs := by simp [p]
      exact False.elim (h ((hits_iff ..).mp i).1)
  simp [nil,h,eq_comm]

theorem witnessed (a rs t v xs) :
    broken a rs t (sample a.move t v xs) = true ↔ ∃ x, x ∈ hits a rs t v xs := by
  simp only [broken,sample,List.any_eq_true,List.mem_map,List.mem_filter,hits,Bool.and_eq_true]
  constructor
  · rintro ⟨_,⟨x,⟨i,k⟩,rfl⟩,g⟩
    exact ⟨x,i,k,g⟩
  · rintro ⟨x,i,k,g⟩
    exact ⟨act x,⟨x,⟨i,k⟩,rfl⟩,g⟩

def byPhase (a : Sale) (rs : List Risk) (t v : Moment) (xs : List EvidenceOfAction)
    (p : Phase) :=
  (hits a rs t v xs).filter fun x => phase a.move (act x) == p

theorem byPhase_iff (a rs t v xs p x) : x ∈ byPhase a rs t v xs p ↔
    Active a t ∧ (∃ r ∈ rs, x ∈ possible a.move r xs t v) ∧ InPhase a.move (act x) p := by
  simp [byPhase,List.mem_filter,hits_iff,phase_iff,and_assoc]

theorem future_hit (a rs t v xs x) : x ∈ byPhase a rs t v xs .future ↔
    x ∈ xs ∧ recorded a.move t v x = true ∧ forbidden a rs (act x) = true := by
  simp only [byPhase,hits,List.mem_filter,beq_iff_eq,Bool.and_eq_true,and_assoc,prospective_iff]
  constructor
  · rintro ⟨i,k,g,_⟩
    exact ⟨i,k,g⟩
  · rintro ⟨i,k,g⟩
    exact ⟨i,k,g,((recorded_iff ..).mp k).2.2.2.1⟩

theorem still_known {a rs t v xs x} (h : x ∈ hits a rs t v xs)
    {u w : Moment} (i : t.through u = true) (j : v.through w = true)
    (k : u.through w = true) : x ∈ hits a rs u w xs := by
  obtain ⟨⟨o,d⟩,r,s,g⟩ := (hits_iff ..).mp h
  exact (hits_iff ..).mpr ⟨⟨o,onward d i⟩,r,s,further _ _ _ _ _ _ g _ _ i j k⟩



theorem discovery_iff (a rs t v w xs x) (valid : Moment.through t v = true) :
    (x ∉ hits a rs t v xs ∧ x ∈ hits a rs t w xs) ↔
    x ∈ hits a rs t w xs ∧ v.earlier x.established = true := by
  simp only [hits,List.mem_filter,Bool.and_eq_true,recorded_iff]
  constructor
  · rintro ⟨no,h⟩
    refine ⟨h,?_⟩
    obtain ⟨i,⟨f,d,_,l,u,_⟩,p⟩ := h
    have ne : ¬ x.established.through v = true := fun e => no ⟨i,⟨f,d,valid,l,u,e⟩,p⟩
    simp only [Moment.through_iff,Moment.before_iff] at *
    omega
  · rintro ⟨h,g⟩
    refine ⟨?_,h⟩
    rintro ⟨_,⟨_,_,_,_,_,e⟩,_⟩
    simp only [Moment.through_iff,Moment.before_iff] at e g
    omega



theorem defects_iff {a t} (h : Active a t) (v xs r ids allowed c) :
    c ∈ defects a.move ((hits a [r] t v xs).map (finding a.move r)) t.day v.day ids allowed ↔
    c = .objection r.objection ∧ ¬ (allowed = true ∧ r.objection ∈ ids) ∧
    ∃ x, x ∈ hits a [r] t v xs := by
  rw [legacy h,appears]
  constructor
  · rintro ⟨y,j,_,e,k⟩
    obtain ⟨x,i,rfl⟩ := List.mem_map.mp j
    subst c
    refine ⟨rfl,fun p => ?_,x,i⟩
    have z := (onlyAccepted ..).mpr p
    exact Bool.false_ne_true (k.symm.trans z)
  · rintro ⟨rfl,k,x,i⟩
    obtain ⟨y,j,g,e,_⟩ := (appears ..).mp (appearsAs i)
    exact ⟨y,j,g,e,Bool.eq_false_iff.mpr (fun p => k ((onlyAccepted ..).mp p))⟩


theorem replace_record (a rs t v pre post x y) :
    (broken a rs t (sample a.move t v (pre ++ x :: post)) = true ∧
     broken a rs t (sample a.move t v (pre ++ y :: post)) = false) ↔
    broken a rs t (sample a.move t v (pre ++ post)) = false ∧
    (recorded a.move t v x = true ∧ fault a rs t (act x) = true) ∧
    ¬ (recorded a.move t v y = true ∧ fault a rs t (act y) = true) := by
  have splitOne (e : EvidenceOfAction) :
      broken a rs t (sample a.move t v (pre ++ e :: post)) = true ↔
      broken a rs t (sample a.move t v (pre ++ post)) = true ∨
      recorded a.move t v e = true ∧ fault a rs t (act e) = true := by
    simp only [witnessed,hits,List.mem_filter,Joint.append,List.mem_cons,Bool.and_eq_true]
    constructor
    · rintro ⟨z,i,k⟩
      rcases i with i | rfl | i
      · exact .inl ⟨z,.inl i,k⟩
      · exact .inr k
      · exact .inl ⟨z,.inr i,k⟩
    · rintro (⟨z,i|i,k⟩|k)
      · exact ⟨z,.inl i,k⟩
      · exact ⟨z,.inr (.inr i),k⟩
      · exact ⟨e,.inr (.inl rfl),k⟩
  rw [← Bool.not_eq_true,← Bool.not_eq_true,splitOne,splitOne]
  exact ⟨fun ⟨l,n⟩ => ⟨fun k => n (.inl k), l.resolve_left (fun k => n (.inl k)),
    fun k => n (.inr k)⟩,fun ⟨n,k,p⟩ => ⟨.inr k,fun z => z.elim n p⟩⟩



def consistent (ws : List Act) :=
  ws.all fun x => ws.all fun y => x.uid != y.uid || x == y

def Unique (ws : List Act) :=
  ∀ x ∈ ws, ∀ y ∈ ws, x.uid = y.uid → x = y

theorem unique_iff (ws) : consistent ws = true ↔ Unique ws := by
  simp only [consistent,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,Unique]
  constructor
  · intro h x i y j k
    exact (h x i y j).resolve_left (fun p => p k)
  · intro h x i y j
    by_cases e : x.uid = y.uid
    · exact .inr (h x i y j e)
    · exact .inl e

def sound (m : Move) (t v : Moment) (xs : List EvidenceOfAction) :=
  t.through v && consistent (sample m t v xs) &&
    xs.all fun x => !(concerns m (act x) && x.time.through t && x.established.through v) ||
      x.time.through x.established

theorem sound_iff (m t v xs) : sound m t v xs = true ↔
    t.through v = true ∧ Unique (sample m t v xs) ∧
    ∀ x ∈ xs, Own m (act x) → x.time.through t = true → x.established.through v = true →
      x.time.through x.established = true := by
  have imp (b c : Bool) : (!b || c) = true ↔ (b = true → c = true) := by
    cases b <;> cases c <;> decide
  simp only [sound,imp,Bool.and_eq_true,own_iff,List.all_eq_true,unique_iff,and_assoc,and_imp]



def Fits (m : Move) (t v : Moment) (xs : List EvidenceOfAction) (complete : Bool)
    (ws : List Act) :=
  sound m t v xs = true ∧ Unique ws ∧
  (∀ x ∈ sample m t v xs, x ∈ ws) ∧
  (complete = true → ∀ x ∈ ws, Own m x → x.time.through t = true → x ∈ sample m t v xs)

theorem minimal {m t v xs} (h : sound m t v xs = true) (c) :
    Fits m t v xs c (sample m t v xs) :=
  ⟨h,((sound_iff ..).mp h).2.1,fun _ i => i,fun _ _ i _ _ => i⟩

theorem persistence {a rs t v xs c ws} (h : Fits a.move t v xs c ws)
    (k : broken a rs t (sample a.move t v xs) = true) : broken a rs t ws = true := by
  obtain ⟨x,i,g⟩ := List.any_eq_true.mp k
  exact List.any_eq_true.mpr ⟨x,h.2.2.1 x i,g⟩

theorem closed_iff {a rs t v xs ws} (h : Fits a.move t v xs true ws) :
    broken a rs t ws = true ↔ broken a rs t (sample a.move t v xs) = true := by
  refine ⟨?_,persistence h⟩
  intro k
  obtain ⟨u,x,i,l,f,g⟩ := (broken_iff ..).mp k
  exact (broken_iff ..).mpr ⟨u,x,h.2.2.2 rfl x i f l,l,f,g⟩

private theorem fresh (ws : List Act) (n : Nat) :
    ∃ k : Nat, n < k ∧ ∀ x ∈ ws, x.uid < k := by
  induction ws generalizing n with
  | nil => exact ⟨n+1,by omega,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,g,p⟩ := ih (max x.uid n)
    refine ⟨k,by omega,?_⟩
    intro y j
    rcases List.mem_cons.mp j with rfl | i
    · exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) g
    · exact p y i

private theorem extend {ws x} (h : Unique ws) (e : ∀ y ∈ ws, y.uid < x.uid) :
    Unique (x :: ws) := by
  intro u i v j w
  rcases List.mem_cons.mp i with rfl | k <;> rcases List.mem_cons.mp j with rfl | l
  · rfl
  · exact False.elim ((Nat.ne_of_lt (e v l)) w.symm)
  · exact False.elim ((Nat.ne_of_lt (e u k)) w)
  · exact h u k v l w



theorem add_one {a rs t v xs} (d : Active a t) (h : sound a.move t v xs = true)
    (q : ∃ r ∈ rs, r.move = a.move) :
    ∃ x, Fits a.move t v xs false (x :: sample a.move t v xs) ∧
      broken a rs t (x :: sample a.move t v xs) = true := by
  obtain ⟨r,i,e⟩ := q
  obtain ⟨k,p,u⟩ := fresh (sample a.move t v xs) a.move.id
  let x : Act := ⟨k,a.move.deal,t,⟨a.move.key,a.move.old,a.move.debtor,r.action⟩⟩
  exact ⟨x,⟨h,extend ((sound_iff ..).mp h).2.1 u,fun y j => List.mem_cons.mpr (.inr j),
    by simp⟩,(broken_iff ..).mpr ⟨d,x,by simp,by simp [x,Moment.through],
    ⟨(Nat.ne_of_lt p).symm,rfl,rfl,rfl,rfl⟩,r,i,e,rfl⟩⟩



def assess (a : Sale) (rs : List Risk) (t v : Moment) (xs : List EvidenceOfAction)
    (complete : Bool) : Evidence :=
  if !sound a.move t v xs then .conflict
  else if broken a rs t (sample a.move t v xs) then .yes
  else if complete || !rs.any (fun r => r.move == a.move) then .no else .unknown

theorem positive_iff (a rs t v xs c) : assess a rs t v xs c = .yes ↔
    sound a.move t v xs = true ∧ ∃ x, x ∈ hits a rs t v xs := by
  rw [← witnessed]
  cases h : sound a.move t v xs <;> cases p : broken a rs t (sample a.move t v xs) <;>
    simp [assess,h,p] <;> split <;> simp

theorem unknown_iff (a rs t v xs c) : assess a rs t v xs c = .unknown ↔
    sound a.move t v xs = true ∧ broken a rs t (sample a.move t v xs) = false ∧
    c = false ∧ ∃ r ∈ rs, r.move = a.move := by
  have E : (∃ r ∈ rs, r.move = a.move) ↔ rs.any (fun r => r.move == a.move) = true := by
    simp [List.any_eq_true]
  rw [E,assess]
  cases sound a.move t v xs <;> cases broken a rs t (sample a.move t v xs) <;>
    cases c <;> cases rs.any (fun r => r.move == a.move) <;> decide



theorem completions {a t} (d : Active a t) (rs v xs c b) :
    (assess a rs t v xs c).allows b = true ↔
      ∃ ws, Fits a.move t v xs c ws ∧ broken a rs t ws = b := by
  cases h : sound a.move t v xs with
  | false => simp [assess,h,Evidence.allows,Fits]
  | true =>
    have ok := minimal h c
    cases p : broken a rs t (sample a.move t v xs) with
    | true =>
      constructor
      · intro e
        have u : b = true := by simpa [assess,h,p,Evidence.allows] using e
        exact ⟨_,ok,p.trans u.symm⟩
      · rintro ⟨w,f,rfl⟩
        simp [assess,h,p,Evidence.allows,persistence f p]
    | false =>
      cases b with
      | false =>
        refine ⟨fun _ => ⟨_,ok,p⟩,fun _ => ?_⟩
        simp [assess,h,p]
        split <;> rfl
      | true =>
        have q : (assess a rs t v xs c).allows true = true ↔
            c = false ∧ ∃ r ∈ rs, r.move = a.move := by
          have E : (∃ r ∈ rs, r.move = a.move) ↔ rs.any (fun r => r.move == a.move) = true := by
            simp [List.any_eq_true]
          rw [E]
          cases c <;> cases z : rs.any (fun r => r.move == a.move) <;> simp [assess,h,p,z,Evidence.allows]
        rw [q]
        constructor
        · rintro ⟨rfl,g⟩
          obtain ⟨x,f,k⟩ := add_one d h g
          exact ⟨_,f,k⟩
        · rintro ⟨w,f,k⟩
          obtain ⟨_,_,_,_,_,r,j,e,_⟩ := (broken_iff ..).mp k
          refine ⟨?_,r,j,e⟩
          cases c
          · rfl
          · exact False.elim (Bool.false_ne_true (p.symm.trans ((closed_iff f).mp k)))




theorem two_futures {a rs t v xs o} (d : duty a t = some o)
    (h : sound a.move t v xs = true) (q : ∃ r ∈ rs, r.move = a.move)
    (clean : broken a rs t (sample a.move t v xs) = false)
    (u : Moment) (later : t.earlier u = true) :
    duty a u = some o ∧
    ∃ ws x, Fits a.move t v xs true ws ∧ Fits a.move t v xs true (x :: ws) ∧
      x.time = u ∧ forbidden a rs x = true ∧
      broken a rs u ws = false ∧ broken a rs u (x :: ws) = true := by
  have forward : t.through u = true := by simp [Moment.through,later]
  have live := onward d forward
  obtain ⟨r,i,e⟩ := q
  obtain ⟨k,p,j⟩ := fresh (sample a.move t v xs) a.move.id
  let x : Act := ⟨k,a.move.deal,u,⟨a.move.key,a.move.old,a.move.debtor,r.action⟩⟩
  have own : Own a.move x := ⟨(Nat.ne_of_lt p).symm,rfl,rfl,rfl,rfl⟩
  have risk : Capable a.move rs x := ⟨r,i,e,rfl⟩
  obtain ⟨start,_,s⟩ := (duty_iff ..).mp d
  have future : a.move.date.earlier u = true ∧ u.through t = false := by
    rw [← Bool.not_eq_true]
    simp only [Moment.through_iff,Moment.before_iff] at *
    omega
  refine ⟨live,_,x,minimal h true,⟨h,extend ((sound_iff ..).mp h).2.1 j,
    fun _ g => List.mem_cons.mpr (.inr g),?_⟩,rfl,
    (forbidden_iff ..).mpr ⟨⟨o.share,s⟩,future.1,own,risk⟩,?_,
    (broken_iff ..).mpr ⟨⟨o,live⟩,x,by simp,by simp [x,Moment.through],own,risk⟩⟩
  · intro _ y w _ l
    rcases List.mem_cons.mp w with rfl | f
    · exact False.elim (Bool.false_ne_true (future.2.symm.trans l))
    · exact f
  · apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨_,y,w,_,b,c⟩ := (broken_iff ..).mp g
    obtain ⟨z,f,rfl⟩ := List.mem_map.mp w
    have l := ((recorded_iff ..).mp (List.mem_filter.mp f).2).2.2.2.1
    exact Bool.false_ne_true (clean.symm.trans ((broken_iff ..).mpr ⟨⟨o,d⟩,act z,w,l,b,c⟩))

end Dogma.Cession.AssignorDuty
