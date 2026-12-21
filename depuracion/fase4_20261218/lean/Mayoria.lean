import CuentaRamas

/- En el reloj h del origen m se pide un socio M para la prolongación n
   que satisfaga 3 M T^h(m) < 4 T^h(n). Ambos relojes tienen corte.
   El parámetro de la progresión se desplaza para incluir las comparaciones
   de pendientes dentro de la propia desigualdad de tamaños. -/
namespace Mayoria
open Salidas Cota Reinicios CitasProporcionales CuentaRamas
open scoped Classical
variable {m H h M D B J A t k y x Y r u K L N P Q : ℕ}

def Llega (x : ℕ) : Prop := ∃ i, iterar i x=1

def Piso (m H J K : ℕ) : Prop :=
  ∀ h≤H, 2 ≤ iterar h m → ∀ L≤J, ∀ r, 0<r → iterar L r=iterar h m → 2*K+1≤r

def prolonga (m B H t : ℕ) := m+2^H*3^B*t

def Visita (P Q m B H J t : ℕ) : Prop :=
  ∃ h≤H, 2 ≤ iterar h m ∧ ∃ D≤J, 0<D ∧ ∃ M, 0<M ∧ M<prolonga m B H t ∧
    iterar D M=iterar h (prolonga m B H t) ∧
    P*M*iterar h m < Q*iterar h (prolonga m B H t)

def Socio := Visita 3 4

def Inicio (P m H J : ℕ) := P*3^(H+J)*(m+1)

def inicio := Inicio 3

theorem alterna (i : ℕ) : iterar i 1=1 ∨ iterar i 1=2 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [Salidas.sumar]
    rcases ih with e|e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem transmite (e : iterar L r=iterar h m) (hr : Llega r) : Llega m := by
  obtain ⟨i,z⟩ := hr
  have n : iterar (h+i) m=iterar L 1 := by
    rw [Salidas.sumar,←e,←Salidas.sumar,add_comm L,Salidas.sumar,z]
  rcases alterna L with a|a <;> rw [a] at n
  · exact ⟨_,n⟩
  · exact ⟨h+i+1,by rw [Salidas.sumar,n];rfl⟩

theorem piso_uno (h : ¬ Llega m) : Piso m H J 1 := by
  intro i _ _ j _ r hr e
  by_contra! b
  apply h
  apply transmite e
  rcases show r=1 ∨ r=2 by omega with c|c
  · exact ⟨0,c⟩
  · exact ⟨1,by rw [c];rfl⟩

theorem cota (h m : ℕ) : iterar h m ≤ 3^h*m := by
  induction h with
  | zero => simp [iterar]
  | succ h ih =>
    have g : T (iterar h m) ≤ 3*iterar h m := by unfold T; split <;> omega
    rw [Salidas.sumar,iterar,iterar,pow_succ',mul_assoc]
    exact g.trans (Nat.mul_le_mul_left 3 ih)

theorem grande (hp : 0<P) (a : h≤H) (b : D≤J) (c : Inicio P m H J ≤ t) (B : ℕ) :
    3^D * (P*iterar h m) < iterar h (prolonga m B H t) := by
  have hm := cota h m
  have u : P*3^(D+h) ≤ P*3^(H+J) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [prolonga,desplaza a]
  calc
    _ ≤ 3^D * (P*(3^h*m)) := by gcongr
    _ = P*3^(D+h)*m := by rw [pow_add];ring
    _ ≤ P*3^(H+J)*m := Nat.mul_le_mul_right _ u
    _ < Inicio P m H J := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ t := c
    _ ≤ _ := (le_trans (Nat.le_mul_of_pos_left t (show 0<2^(H-h) by positivity))
      (Nat.le_mul_of_pos_left _ (show 0<3^(peso h m+B) by positivity))).trans
        (Nat.le_add_left _ _)

theorem precio (e : P*M*y < Q*iterar D M)
    (ht : 3^D*(P*y) < iterar D M) : 2^D*(P*y) ≤ Q*3^peso D M := by
  by_contra! h
  have c := ImparesSocio.altos D M
  have d : (Q*3^peso D M+1)*iterar D M ≤ 2^D*(P*y)*iterar D M :=
    Nat.mul_le_mul_right _ h
  have q : 2^D*(P*y)*iterar D M ≤ Q*3^peso D M*iterar D M + 3^D*(P*y) := by
    calc
      _ ≤ 2^D*(iterar D M+1)*(P*y) := by
          rw [mul_right_comm (2^D) (P*y)];gcongr;omega
      _ ≤ (3^peso D M*M+3^D)*(P*y) := Nat.mul_le_mul_right _ c
      _ = 3^peso D M*(P*M*y)+3^D*(P*y) := by ring
      _ ≤ 3^peso D M*(Q*iterar D M)+3^D*(P*y) := by gcongr
      _ = _ := by ring
  rw [add_mul,one_mul] at d
  omega

theorem ganancia (e : iterar L r=y) (g : 2^L*(P*y)≤Q*3^peso L r) (hy : 0<y) :
    P*r ≤ Q := by
  have z := BasesPadres.cota L r
  rw [e] at z
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^L*y by positivity)
  calc
    _ = (2^L*(P*y))*r := by ring
    _ ≤ Q*3^peso L r*r := Nat.mul_le_mul_right _ g
    _ = Q*(3^peso L r*r) := mul_assoc _ _ _
    _ ≤ Q*(2^L*y) := Nat.mul_le_mul_left _ z
    _ = _ := mul_comm _ _


theorem centro_peso (hy : 0<y) (hk : 0<k) (p : ∀ L≤D, ∀ r, 0<r → iterar L r=y → Q<P*r)
    (e : iterar D M=y+3^k*t) (g : 2^D*(P*y)≤Q*3^peso D M) :
    ∃ i L r, D=i+L ∧ r%2=1 ∧ iterar L r=y ∧ peso L r=k ∧
      iterar i M=r+2^L*t ∧ P*r*2^i≤Q*3^peso i M := by
  have more : k < peso D M := by
    by_contra! z
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le z
    rw [hd,pow_add,mul_assoc,add_comm] at e
    obtain ⟨r,_,hw,he⟩ := ImparesSocio.retiro e
    rw [←hw] at g
    have lo : 0<r := by
      by_contra! a
      rw [show r=0 by omega,cero] at he
      omega
    have hi := p _ (Nat.le_refl _) _ lo he
    have := ganancia he g hy
    omega
  obtain ⟨i,L,hD,hl,ho,hw⟩ := corta_impar hk more.le
  subst D
  rw [Salidas.sumar,add_comm,←hw] at e
  obtain ⟨r,hr,hp,he⟩ := ImparesSocio.retiro e
  have hodd : r%2=1 := by
    cases L with
    | zero => omega
    | succ L => rw [hr,pow_succ',mul_assoc] at ho; omega
  refine ⟨i,L,r,rfl,hodd,he,hp.trans hw,hr,?_⟩
  rw [sumaPeso,hw,←he,pow_add,pow_add] at g
  have low := BasesPadres.cota L r
  rw [hp,hw] at low
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^k by positivity)
  calc
    _ = P*2^i*(3^k*r) := by ring
    _ ≤ P*2^i*(2^L*iterar L r) := Nat.mul_le_mul_left _ low
    _ = 2^i*2^L*(P*iterar L r) := by ring
    _ ≤ _ := by rw [mul_assoc Q];exact g

def Marca (P Q m B H J r t : ℕ) : Prop :=
  ∃ h≤H, ∃ L, Alineados m B h r L ∧
     Vale J (P*r) Q (r+2^(L+(H-h))*t)

theorem marca (hp : Piso m H J K) (hk : Q<P*(2*K+1)) (hb : 0<B) (ht : Inicio P m H J≤t)
    (he : Visita P Q m B H J t) :
    ∃ u, K≤u ∧ u≤Q*3^J ∧ Marca P Q m B H J (2*u+1) t := by
  obtain ⟨h,a,hy,D,b,_,M,_,_,e,f⟩ := he
  have hP : 0<P := by by_contra! a; rw [show P=0 by omega,zero_mul] at hk;omega
  have g : 2^D*(P*iterar h m)≤Q*3^peso D M := by
    apply precio
    · rwa [e]
    · rw [e]; exact grande hP a b ht B
  have small : ∀ L≤D, ∀ r, 0<r → iterar L r=iterar h m → Q<P*r :=
    fun L hl r hr ex => hk.trans_le (Nat.mul_le_mul_left _ (hp h a hy L (hl.trans b) r hr ex))
  rw [prolonga,desplaza a] at e
  obtain ⟨i,L,r,d,ho,ey,w,er,z⟩ := centro_peso (by omega)
    (show 0<peso h m+B by omega) small e g
  have lo := hp h a hy L (by omega) r (by omega) ey
  have hi : P*r ≤ Q*3^J := by
    have h1 : P*r ≤ P*r*2^i := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : peso i M≤J := (tope _ _).trans (by omega)
    exact h1.trans (z.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h2)))
  have rle := Nat.le_mul_of_pos_left r hP
  refine ⟨r/2,by omega,by omega,?_⟩
  rw [show 2*(r/2)+1=r by omega]
  exact ⟨h,a,L,⟨ey,w⟩,i,by omega,M,by rw [pow_add,mul_assoc];exact er,z⟩


theorem una (P Q m B H J A K N : ℕ) (hn : 3^J ∣ N) :
    4*P^2*K*(K+1)*casos N (fun t => Marca P Q m B H J (2*K+1) (A+t)) ≤ Q^2*N := by
  let r := 2*K+1
  by_cases v : ∃ h≤H, ∃ L, Alineados m B h r L
  · obtain ⟨h,hh,L,p⟩ := v
    let c := 2^(L+(H-h))
    have ub := cuenta (P*r) Q J (r+c*A) N (potencia_dos (L+(H-h))) hn
    have f : casos N (fun t => Marca P Q m B H J r (A+t)) ≤
        casos N (fun t => Vale J (P*r) Q (r+c*A+c*t)) := by
      apply incluir
      rintro t _ ⟨i,hi,j,q,e⟩
      have d := desfase (r:=r) (by unfold r;omega) p q
      rw [show j+(H-i)=L+(H-h) by omega, mul_add _ A t,←add_assoc] at e
      exact e
    have z := (Nat.mul_le_mul_left ((P*r)^2) f).trans ub
    unfold r at z
    have e := Nat.zero_le (casos N (fun t => Marca P Q m B H J (2*K+1) (A+t)))
    linarith only [z,Nat.mul_le_mul_left (P^2) e]
  · have h : casos N (fun t => Marca P Q m B H J r (A+t))=0 := by
      apply ninguna
      rintro t _ ⟨h,hh,L,p,_⟩
      exact v ⟨h,hh,L,p⟩
    unfold r at h
    rw [h,mul_zero];omega

def Franja (P Q m B H J K n t : ℕ) : Prop :=
  ∃ u, K≤u ∧ u<K+n ∧ Marca P Q m B H J (2*u+1) t

theorem franja (P Q m B H J A N n : ℕ) (hn : 3^J ∣ N) :
    4*P^2*K*casos N (fun t => Franja P Q m B H J K n (A+t)) ≤ Q^2*N := by
  induction n generalizing K with
  | zero =>
    have z : casos N (fun t => Franja P Q m B H J K 0 (A+t))=0 := by
      apply ninguna
      rintro t _ ⟨u,_,_,_⟩
      omega
    rw [z,mul_zero];omega
  | succ n ih =>
    have d : casos N (fun t => Franja P Q m B H J K (n+1) (A+t)) ≤
        casos N (fun t => Marca P Q m B H J (2*K+1) (A+t)) +
        casos N (fun t => Franja P Q m B H J (K+1) n (A+t)) := by
      apply CuentaRamas.union
      rintro t _ ⟨u,a,b,e⟩
      by_cases g : u=K
      · subst u; exact Or.inl e
      · exact Or.inr ⟨u,by omega,by omega,e⟩
    have q := Nat.mul_le_mul_left K (ih (K:=K+1))
    have v := Nat.mul_le_mul_left (4*P^2*K*(K+1)) d
    have a := una P Q m B H J A K N hn
    apply Nat.le_of_mul_le_mul_left _ (show 0<K+1 by omega)
    linarith only [q,v,a]

theorem proporcional (hp : Piso m H J K) (hk : Q<P*(2*K+1)) (hb : 0<B)
    (ha : Inicio P m H J ≤ A) (hn : 3^J ∣ N) :
    4*P^2*K*casos N (fun t => Visita P Q m B H J (A+t)) ≤ Q^2*N := by
  have v : casos N (fun t => Visita P Q m B H J (A+t)) ≤
      casos N (fun t => Franja P Q m B H J K (Q*3^J+1) (A+t)) := by
    apply incluir
    intro t _ h
    obtain ⟨u,a,b,e⟩ := marca hp hk hb (ha.trans (Nat.le_add_right A t)) h
    exact ⟨u,a,by omega,e⟩
  exact (Nat.mul_le_mul_left _ v).trans (franja _ _ _ _ _ _ _ _ _ hn)



theorem cota_mayoria (hp : Piso m H J K) (hk : 0<K) (hb : 0<B)
    (ha : inicio m H J ≤ A) (hn : 3^J ∣ N) :
    9*K*casos N (fun t => Socio m B H J (A+t)) ≤ 4*N := by
  have f := proporcional hp (P:=3) (Q:=4) (by omega) hb ha hn
  unfold Socio
  linarith only [f]

theorem dos (hm : 1<m) (he : Llega m) : ∃ h, iterar h m=2 := by
  obtain ⟨i,e⟩ := he
  cases i with
  | zero => rw [iterar] at e;omega
  | succ h =>
    refine ⟨h,?_⟩
    rw [Salidas.sumar,iterar,iterar,T] at e
    split at e <;> omega

theorem total (hm : 1<m) (he : iterar h m=2)
    (a : h≤H) (b : 0<B) (c : 0<J) (t : ℕ) : Socio m B H J t := by
  have dv : 3 ∣ 3^(peso h m+B)*(2^(H-h)*t) := by
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨d,hd⟩ := dv
  have z : iterar h (prolonga m B H t) = 2+3*d := by
    rw [prolonga,desplaza a,he,hd]
  refine ⟨h,a,by omega,1,c,by decide,1+2*d,by omega,?_,?_,?_⟩
  · have f := BasesPadres.cota h m
    rw [he] at f
    have g : (3^(peso h m+B)*(2^(H-h)*t))*m ≤ 2*(2^H*3^B*t) := by
      calc
        _ = (3^peso h m*m)*(3^B*2^(H-h)*t) := by rw [pow_add];ring
        _ ≤ (2^h*2)*(3^B*2^(H-h)*t) := by gcongr
        _ = _ := by
          conv => rhs; rw [←Nat.add_sub_of_le a,pow_add]
          ring
    rw [hd] at g
    have r := Nat.mul_le_mul_left (3*d) (show 2≤m by omega)
    unfold prolonga
    omega
  · rw [z,iterar,iterar,T];split <;> omega
  · rw [he,z];omega

def Supera (m B H J A N : ℕ) : Prop :=
  N < 2*casos N (fun t => Socio m B H J (A+t))

theorem basta (hb : 0<B) (ha : inicio m H J≤A) (hn : 3^J ∣ N)
    (h : Supera m B H J A N) : Llega m := by
  by_contra e
  have := cota_mayoria (piso_uno (H:=H) (J:=J) e) (by decide) hb ha hn
  unfold Supera at h
  omega

theorem criterio (hm : 1<m) (hb : 0<B) :
    Llega m ↔ ∃ H J, 0<J ∧ Supera m B H J (inicio m H J) (3^J) := by
  constructor
  · intro he
    obtain ⟨h,d⟩ := dos hm he
    refine ⟨h,1,by decide,?_⟩
    have k : ∀ t, Socio m B h 1 (inicio m h 1+t) :=
        fun _ => total hm d (Nat.le_refl _) hb (by decide) _
    simp [Supera,casos,lista,k]
  · rintro ⟨H,J,_,e⟩
    exact basta hb (Nat.le_refl _) dvd_rfl e

theorem exacta (hm : 1<m) (hb : 0<B) (hj : 0<J) (ha : inicio m H J≤A)
    (hn : 3^J ∣ N) (hp : 0<N) :
    Supera m B H J A N ↔ ∃ h≤H, iterar h m=2 := by
  constructor
  · intro s
    by_contra ne
    have f : Piso m H J 1 := by
      intro h a g L _ r hr er
      by_contra! w
      have d : iterar h m=1 ∨ iterar h m=2 := by
        rcases show r=1 ∨ r=2 by omega with z|z
        · rw [←er,z]
          exact alterna L
        · rw [←er,z]
          exact alterna (L+1)
      exact ne ⟨h,a,by omega⟩
    have := cota_mayoria f (by decide) hb ha hn
    unfold Supera at s
    omega
  · rintro ⟨h,a,d⟩
    have f : ∀ t, Socio m B H J (A+t) := fun _ => total hm d a hb hj _
    simp [Supera,casos,lista,f]
    omega

end Mayoria
#print axioms Mayoria.proporcional
#print axioms Mayoria.exacta
#print axioms Mayoria.cota_mayoria
#print axioms Mayoria.total
#print axioms Mayoria.basta
#print axioms Mayoria.criterio
