import CodexBTransporte
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/- Codex B. Un cierre directo en una de cinco subfamilias homólogas,
   y ausencia de pase en las otras cuatro con los dos tritos del padre. -/
namespace CodexBSeparacion
open Salidas Reinicios PrecioLibre CodexBTransporte

def aplica (j v B x d p y : Nat) : Bool :=
  decide (p≤v+2 ∧ d≤p+B ∧ 2^d*3^v≤2^j*3^p ∧ (2^d*3^v=2^j*3^p → y<x))

def busca (j v B x : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, d,p,z => aplica j v B x d p z
  | n+1,d,p,z => aplica j v B x d p z ||
    (decide (d<p+B) && busca j v B x n (d+1) p (2*z)) ||
    (decide (p<v+2 ∧ z%3=2) && busca j v B x n (d+1) (p+1) ((2*z-1)/3))

theorem cubre {j v B x n d p m y : Nat} (k : m≤n)
    (l : p+peso m y≤v+2) (c : d+m≤p+peso m y+B)
    (r : precio j v (d+m) (p+peso m y) x y) :
    busca j v B x n d p (iterar m y) = true := by
  induction m generalizing n d p with
  | zero =>
    simp only [peso,Nat.add_zero] at l c r
    have a : aplica j v B x d p y=true :=
      decide_eq_true ⟨l,c,r⟩
    cases n <;> simp [busca,iterar,a]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      let z:=iterar m y
      have w : peso (m+1) y=peso m y+z%2 := by
        rw [IntervaloVisita.suma,peso,peso,Nat.add_zero]
      have e : iterar (m+1) y=T z := sumar m 1 y
      have f : d+(m+1)=d+1+m := by omega
      have q:=UltimoImpar.tope m y
      rw [w] at l c r
      rw [f] at r
      rw [busca, e, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      rcases Nat.mod_two_eq_zero_or_one z with b|b
      · left; right
        have a : 2*T z=z := by unfold T; rw [ite_eq_left b]; omega
        rw [a]
        rw [b,Nat.add_zero] at r
        exact ⟨decide_eq_true (by omega),ih (by omega) (by omega) (by omega) r⟩
      · right
        have a : T z%3=2 ∧ (2*T z-1)/3=z := by
          unfold T
          rw [ite_eq_right (by omega : ¬z%2=0)]
          omega
        rw [a.2]
        rw [b,show p+(peso m y+1)=p+1+peso m y by omega] at r
        exact ⟨decide_eq_true ⟨by omega,a.1⟩,ih (by omega) (by omega) (by omega) r⟩

theorem descarta {j v B x z : Nat}
    (h : busca j v B x (v+2+B) 0 0 z = false) : ¬conPares j v 2 B x z := by
  rintro ⟨m,y,a,l,c,r⟩
  have b:=cubre (n:=v+2+B) (p:=0) (d:=0) (m:=m) (y:=y) (B:=B)
    (j:=j) (v:=v) (x:=x) (by omega) (by omega) (by omega) (by simpa using r)
  rw [a,h] at b
  contradiction

theorem libre {j v x z : Nat}
    (h : busca j v (j+1-v) x (v+2+(j+1-v)) 0 0 z = false) :
    ¬pase j v 2 x z := by
  rintro ⟨m,y,a,l,r⟩
  have q:=PrecioLibre.pares (c:=1) r l (by decide)
  exact descarta h ⟨m,y,a,l,by omega,r⟩

def resiste (j x : Nat) : Prop :=
  ∀ t i, i≤j → let a:=x+2^j*(9*t)
              ¬pase i (peso i a) 2 a (iterar i a)

theorem eleva {j v x z : Nat}
    (w : peso j x=v) (c : iterar j x=z)
    (h : busca j v (j+1-v) x (v+2+(j+1-v)) 0 0 z=false) :
    resiste j x := by
  intro t i b
  dsimp only
  intro a
  obtain ⟨m,r⟩:=Nat.exists_eq_add_of_le b
  have p:=PrecioLibre.sigue a m
  rw [←IntervaloVisita.suma,←sumar,←r,(alzar j x (9*t)).1,(alzar j x (9*t)).2,w,c] at p
  apply libre h
  apply (PrecioLibre.clase j v 2 x z t).mp
  rw [Nat.pow_add,Nat.mul_assoc (3^v)]
  exact p

theorem cuatro : resiste 23 17814639 ∧ resiste 23 59757679 ∧
    resiste 23 68146287 ∧ resiste 23 42980463 := by
  exact ⟨eleva (j:=23) (x:=17814639) (v:=15) (z:=30472355) (by decide +kernel) (by decide +kernel) (by decide +kernel),
         eleva (j:=23) (x:=59757679) (v:=15) (z:=102216890) (by decide +kernel) (by decide +kernel) (by decide +kernel),
         eleva (j:=23) (x:=68146287) (v:=15) (z:=116565797) (by decide +kernel) (by decide +kernel) (by decide +kernel),
         eleva (j:=23) (x:=42980463) (v:=15) (z:=73519076) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem antes : resiste 22 9426031 :=
  eleva (j:=22) (x:=9426031) (v:=14) (z:=10748965) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem octavo (t : Nat) :
    let x:=9426031+75497472*t
    ¬conPares 23 (peso 23 x) 2 8 x (iterar 23 x) := by
  have c : peso 23 9426031=15 ∧ iterar 23 9426031=16123448 := by decide +kernel
  have q : busca 23 15 8 9426031 25 0 0 16123448=false := by decide +kernel
  have r : 75497472*t=2^23*(9*t) := by omega
  dsimp only
  rw [r,(alzar 23 9426031 (9*t)).1,(alzar 23 9426031 (9*t)).2,c.1,c.2,
      ←Nat.mul_assoc (3^15) 9]
  exact fun f=>descarta q ((conPares_clase 23 15 2 8 9426031 16123448 t).mp f)

theorem noveno (t : Nat) :
    let x:=9426031+75497472*t
    let y:=8378695+67108864*t
    0<y ∧ y<x ∧ iterar 26 y=iterar 23 x ∧ peso 26 y=17 ∧ peso 23 x=15 ∧
      conPares 23 (peso 23 x) 2 9 x (iterar 23 x) := by
  have c : peso 23 9426031=15 ∧ iterar 23 9426031=16123448 ∧
    peso 26 8378695=17 ∧ iterar 26 8378695=16123448 := by decide +kernel
  have r : 75497472*t=2^23*(9*t) := by omega
  have m:=alinear (9*t) t (c.2.2.2.trans c.2.1.symm)
  rw [c.1,c.2.2.1,←Nat.mul_assoc (3^15) 9,←r] at m
  have eq : iterar 26 (8378695+67108864*t)=iterar 23 (9426031+75497472*t) := m.mpr rfl
  have py : peso 26 (8378695+67108864*t)=17 :=
    (alzar 26 8378695 t).2.trans c.2.2.1
  have px := (alzar 23 9426031 (9*t)).2.trans c.1
  rw [←r] at px
  have d : 0<8378695+67108864*t ∧ 8378695+67108864*t<9426031+75497472*t := by omega
  refine ⟨d.1,d.2,eq,py,px,26,8378695+67108864*t,eq,?_,?_,?_⟩
  · rw [py,px]; decide
  · rw [py]; decide
  · rw [py,px]
    exact ⟨by decide,fun h=>False.elim ((by decide : ¬2^26*3^15=2^23*3^17) h)⟩

theorem mismaPalabra (q : Nat) :
    ∀ i<23, iterar i (9426031+8388608*q)%2=iterar i 9426031%2 :=
  bits (x:=9426031) (j:=23) (q:=q)

theorem columnas :
    17814639=9426031+2^23*1 ∧ 59757679=9426031+2^23*6 ∧
    68146287=9426031+2^23*7 ∧ 42980463=9426031+2^23*4 ∧
    17814639=119919+589824*30 ∧ 59757679=185455+589824*101 ∧
    68146287=316527+589824*115 ∧ 42980463=513135+589824*72 ∧
    9426031=578671+589824*15 ∧ 75497472=589824*128 := by decide +kernel

#print axioms cubre
#print axioms libre
#print axioms cuatro
#print axioms antes
#print axioms octavo
#print axioms noveno
#print axioms mismaPalabra
#print axioms columnas
end CodexBSeparacion
