import Dogma.LaterBargainPair

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
namespace Dogma.Redress.Cap.LaterBargain.Tests
open Agreement (Answer)



def t1 : Moment := ⟨4,1⟩
def t2 : Moment := ⟨4,2⟩
def t3 : Moment := ⟨4,3⟩
def t4 : Moment := ⟨4,4⟩
def debt : Bond := ⟨27,11,6,.agreement,12,13,.doAct,.thing 51,3⟩
def incident : Incident := ⟨debt,t2,.defective⟩
def file : Intent.File :=
  ⟨⟨⟨false,false,none,.unrelated,.general⟩,incident,⟨t2,.yes⟩,some (t2,.simple),
     ⟨⟨t2,.unknown⟩,⟨t2,.unknown⟩⟩,[],some ⟨6,0⟩⟩,
   ⟨t2,.unknown⟩,⟨6,0⟩,⟨28,11,27,13,12,t2,true,5,100⟩,
   ⟨incident,17,1,70,30,false,false⟩,some ⟨35,.breach 17 .defective,.losses,some 80,false⟩,
   ⟨11,27,12,13,60,t1,true,false,false,false⟩,⟨28,5,t2⟩⟩

def trial : Trial := ⟨file,t3⟩
def author : Reading := ⟨⟨some [],[]⟩,.author,.part,.leaveOpen⟩
def common : Reading := {author with reach := .common}
def blocked : Answer := ⟨⟨.absence,false,true,false,80⟩,80,false,false,[]⟩
def allowed (n : Nat) : Answer := ⟨⟨.absence,false,false,false,n⟩,80,true,false,[]⟩

def ceiling65 : Trial := ⟨{file with terms := {file.terms with cap := 65}},t3⟩
def buyer : Trial := ⟨{file with terms := {file.terms with consumer := true}},t3⟩



theorem waive77_change :
    Intent.views file .author .part .leaveOpen = [blocked.finding] ∧
    Intent.views trial.second .author .part .leaveOpen = [(allowed 60).finding] ∧
    Intent.views ceiling65.file .author .part .leaveOpen = [blocked.finding] ∧
    Intent.views ceiling65.second .author .part .leaveOpen = [(allowed 65).finding] ∧
    pairs trial author = [(blocked,allowed 60)] ∧
    pairs ceiling65 author = [(blocked,allowed 65)] ∧
    pairs trial common = [(allowed 60,allowed 60)] ∧
    pairs buyer common = [(blocked,allowed 60)] ∧
    pairs buyer author = [(blocked,allowed 60)] := by
  repeat' first | apply And.intro | rfl

def tie : Intent.File := {file with terms := {file.terms with signed := t2}}
def obstacle : Trial := ⟨{file with terms := {file.terms with otherBar := true}},t3⟩

theorem boundary :
    trial.first.day = trial.event.day ∧ trial.event.day = trial.later.day ∧
    Ordered trial ∧ void400 .author file.entry file.statute file.terms = true ∧
    void400 .author tie.entry tie.statute tie.terms = false ∧
    due .author tie.entry tie.statute tie.terms tie.cut = 60 ∧
    legal author tie = [] ∧ pairs ⟨tie,t3⟩ author = [] ∧
    pairs ⟨file,t2⟩ author = [] ∧ pairs ⟨file,t1⟩ author = [] ∧
    legal author trial.second = [allowed 60] ∧
    pairs trial {author with register := ⟨none,[]⟩} = [] ∧
    pairs ⟨{file with terms := {file.terms with debt := 91}},t3⟩ author = [] ∧
    pairs ⟨{file with cut := t2},t3⟩ author = [] ∧
    pairs obstacle author =
      [({blocked with independent := true},⟨⟨.absence,false,false,false,80⟩,80,false,true,[]⟩)] := by
  repeat' first | apply And.intro | rfl

def news : Information := ⟨t2,0,[⟨40,0,1⟩,⟨75,0,2⟩,⟨120,0,3⟩]⟩
def delayed : Information := {news with arrives := t4}
def indistinct : Information := {news with rest := [⟨40,0,0⟩,⟨75,0,2⟩,⟨120,0,3⟩]}
def high : Information := {news with rest := [⟨120,0,3⟩]}

def walk : Move := ⟨debt,13,.decline,t1,t4,0,-40⟩
def strike : Move := ⟨debt,13,.omit,t1,t4,0,100⟩
def otherSide : Move := ⟨debt,12,.decline,t1,t4,4,19⟩
def substitute : Move := ⟨debt,13,.replace 42,t3,t3,10,-5⟩
def market (a : Move) : Market := ⟨[walk,strike,otherSide,a],fun _ => 12,5⟩
def basic := market substitute
def costlier := market {substitute with cost := 11}
def richer := market {substitute with gross := 16}
def steady := market {substitute with opens := t1}
def depleted : Market := {basic with cash := fun _ => 9}

theorem information :
    values trial news t1 damage = [100,40,75,120] ∧
    values trial news t1 (stake trial) = [20,0,15,20] ∧
    values trial news t3 damage = [100] ∧ values trial news t3 (stake trial) = [20] ∧
    learns trial news damage = true ∧ learns trial news (stake trial) = true ∧
    outlook trial news basic t1 = .unknown ∧ outlook trial news basic t3 = .yes ∧
    learns trial high damage = true ∧ learns trial high (stake trial) = false ∧
    learns trial indistinct (stake trial) = true ∧
    uncertain trial indistinct t3 (stake trial) = true ∧
    outlook trial indistinct basic t3 = .unknown ∧
    learns trial delayed damage = false ∧ learns trial delayed (stake trial) = false ∧
    outlook trial delayed basic t3 = .unknown := by
  repeat' first | apply And.intro | rfl



theorem access :
    can trial basic .creditor t1 .decline = true ∧
    can trial basic .creditor t1 .omit = false ∧
    can trial basic .creditor t3 .omit = false ∧
    can trial basic .creditor t1 (.replace 42) = false ∧
    can trial basic .creditor t3 (.replace 42) = true ∧
    can trial depleted .creditor t3 (.replace 42) = false ∧
    can trial costlier .creditor t3 (.replace 42) = true ∧
    stand trial news basic .creditor t3 0 = true ∧
    stand trial news basic .creditor t3 1 = false ∧
    stand trial news costlier .creditor t3 0 = false ∧
    stand trial news depleted .creditor t3 0 = false ∧
    options trial (market {substitute with route := .replace 12}) .creditor t3 = [walk] ∧
    options trial (market {substitute with bond := {debt with key := 2}}) .creditor t3 = [walk] := by
  repeat' first | apply And.intro | rfl


theorem separate :
    options trial steady .creditor t1 = options trial steady .creditor t3 ∧
    weaker trial news steady t1 = true ∧ weaker trial news steady t3 = false ∧
    weaker trial delayed steady t3 = true ∧
    weaker trial delayed richer t1 = true ∧ weaker trial delayed richer t3 = false ∧
    weaker trial news costlier t1 = true ∧ weaker trial news costlier t3 = true ∧
    weaker trial news basic t1 = true ∧ weaker trial news basic t3 = false := by
  repeat' first | apply And.intro | rfl

def outcome (m : Market) :=
  (run trial author news m).map fun r =>
    (r.beforeLaw.reaction,r.beforeLaw.finding.amount,r.afterLaw.reaction,
     r.afterLaw.finding.amount,r.betterLoss,r.betterConcession,
     r.initial.creditorExit,r.subsequent.creditorExit)

theorem one_cost :
    outcome basic = [(.void,80,.outside,60,true,true,false,true)] ∧
    outcome costlier = [(.void,80,.outside,60,true,true,false,false)] := by
  exact ⟨rfl,rfl⟩



def expiring : Move := {substitute with opens := t1, expires := t1}
def lost := market expiring

theorem margins (k : Int) :
    (stand trial news lost .creditor t1 k = true ↔ k ≤ -20) ∧
    (stand trial news lost .creditor t3 k = true ↔ k ≤ -25) ∧
    (stand trial news lost .debtor t1 k = true ↔ k ≤ 0) ∧
    (stand trial news lost .debtor t3 k = true ↔ k ≤ 0) := by
  have l : possible trial news t1 = [⟨70,30,0⟩,⟨40,0,1⟩,⟨75,0,2⟩,⟨120,0,3⟩] := rfl
  have r : possible trial news t3 = [⟨70,30,0⟩] := rfl
  have a : options trial lost .creditor t1 = [walk,expiring] := rfl
  have b : options trial lost .creditor t3 = [walk] := rfl
  have c : options trial lost .debtor t1 = [otherSide] := rfl
  have d : options trial lost .debtor t3 = [otherSide] := rfl
  have p : stake trial ⟨70,30,0⟩ = 20 := rfl
  have q : stake trial ⟨40,0,1⟩ = 0 := rfl
  have u : stake trial ⟨75,0,2⟩ = 15 := rfl
  have v : stake trial ⟨120,0,3⟩ = 20 := rfl
  simp only [stand,l,r,a,b,c,d,List.any_cons,List.all_cons,List.any_nil,List.all_nil,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,accept,p,q,u,v,
    show lost.rebate = 5 from rfl,walk,expiring,substitute,otherSide]
  simp <;> omega

theorem no_inevitable_gain :
    (blocked,allowed 60) ∈ pairs trial author ∧
    learns trial news damage = true ∧ learns trial news (stake trial) = true ∧
    uncertain trial news t3 (stake trial) = false ∧
    weaker trial news lost t1 = true ∧ weaker trial news lost t3 = true ∧
    (∀ k, stand trial news lost .creditor t3 k = true →
      stand trial news lost .creditor t1 k = true) ∧
    stand trial news lost .creditor t1 (-20) = true ∧
    stand trial news lost .creditor t3 (-20) = false := by
  refine ⟨by rw [waive77_change.2.2.2.2.1]; exact List.mem_cons_self ..,
    rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  intro k h
  exact (margins k).1.mpr (Int.le_trans ((margins k).2.1.mp h) (by decide))



def unbound (consumer : Bool) : Trial :=
  ⟨{file with terms := {file.terms with adhesion := false,consumer := consumer}},t3⟩
def scarce : Market := {basic with menu := [walk,otherSide]}
def known : Information := {news with arrives := t1}

theorem motives_not_test :
    pairs (unbound false) author = [(allowed 60,allowed 60)] ∧
    weaker (unbound false) news scarce t1 = true ∧
    uncertain (unbound false) news t1 (stake (unbound false)) = true ∧
    pairs (unbound true) author = [(blocked,allowed 60)] ∧
    can (unbound true) basic .creditor t1 .omit = true ∧
    weaker (unbound true) known basic t1 = false ∧
    uncertain (unbound true) known t1 (stake (unbound true)) = false ∧
    learns (unbound true) known damage = false := by
  repeat' first | apply And.intro | rfl



theorem refusal_is_not_leverage :
    can trial lost .creditor t1 .decline = true ∧
    keepOriginal trial lost t1 = false ∧ keepOriginal trial lost t3 = true ∧
    can trial lost .creditor t3 .omit = false ∧
    options trial lost .creditor t3 = [walk] ∧
    stand trial news lost .creditor t3 0 = false ∧
    weaker trial news lost t3 = true := by
  repeat' first | apply And.intro | rfl

def rival : Move := {substitute with opens := t1,gross := 0}



theorem risk_if_missed :
    Accessible buyer (market rival) .creditor t1 rival ∧
    (∃ w, Compatible buyer news t1 w ∧
      0 ≤ ((market rival).rebate : Int) + rival.cost - rival.gross ∧
      ((market rival).rebate : Int) + rival.cost - rival.gross < stake buyer w) ∧
    accept buyer (market rival) .creditor (realized buyer news) = -15 ∧
    accept buyer (market rival) .creditor ⟨40,0,1⟩ = 5 := by
  have p := (overlooked_iff buyer news (market rival) t1 rival).mp
    ⟨by decide,by decide,rfl⟩
  exact ⟨p.1,p.2,rfl,rfl⟩

end Dogma.Redress.Cap.LaterBargain.Tests
