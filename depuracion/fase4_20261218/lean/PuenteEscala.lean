import TodasHormigas

/- Tras la misma cabecera de longitud j (con restos quizá diferentes),
   un reloj consume un bit más. Los pesos se pueden igualar antes de
   forzar la fusión de dos rectas paralelas. -/
namespace PuenteEscala
open Salidas Reinicios HormigasCasilla
set_option maxHeartbeats 1500000

theorem impar {a : Nat} (ha : a%2=1) (i : Nat) : (3^i*a)%2=1 := by
  induction i with
  | zero => simpa
  | succ i ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega

theorem busca (j x a : Nat) (ha : a%2=1) (e : Nat) (he : e≤1) :
    ∃ b<2,peso (j+1) (x+2^j*(a*b))=peso j x+e := by
  by_cases h : iterar j x%2=e
  · exact ⟨0,by decide,by simp [puesto,h]⟩
  refine ⟨1,by decide,?_⟩
  rw [Nat.mul_one,puesto,(alzar j x a).1,(alzar j x a).2]
  have := impar ha (peso j x)
  omega

theorem completa (j x a k w : Nat) (ha : a%2=1)
    (lo : peso j x ≤ w) (hi : w ≤ peso j x+k) :
    ∃ b<2^k,peso (j+k) (x+2^j*(a*b))=w := by
  induction k generalizing j x with
  | zero =>
    exact ⟨0,by decide,by simpa using Nat.le_antisymm lo hi⟩
  | succ k ih =>
    let e := if peso j x=w then 0 else 1
    obtain ⟨b,hb,p⟩:=busca j x a ha e (by unfold e; split <;> omega)
    obtain ⟨r,hr,q⟩:=ih (j+1) (x+2^j*(a*b))
      (by rw [p]; unfold e; split <;> omega) (by rw [p]; unfold e; split <;> omega)
    refine ⟨b+2*r,by rw [Nat.pow_succ]; omega,?_⟩
    rw [show j+k.succ=j+1+k by omega,Nat.mul_add,Nat.mul_add,←Nat.add_assoc,
        Nat.mul_left_comm a 2,←Nat.mul_assoc (2^j) 2,←Nat.pow_succ]
    exact q

theorem suma_peso (j k x : Nat) : peso (j+k) x=peso j x+peso k (iterar j x) := by
  induction j generalizing x with
  | zero => simp [peso,iterar]
  | succ j ih => rw [Nat.succ_add,peso,peso,iterar,ih,Nat.add_assoc]

def fila (j a x b : Nat) := x+2^j*(a*b)

theorem doble {u v j k a n w : Nat} (ha : a%2=1)
    (hu : peso j u=w) (hv : peso k v=w)
    (hn : 3^n*((iterar k v:Int)-iterar j u).natAbs^5≤32^n) :
    ∃ r<2^(n+10),∀ q, let t:=r+2^(n+10)*q
      iterar (j+(n+10)) (fila j a u t) = iterar (k+(n+10)) (fila k a v t) ∧
      peso (j+(n+10)) (fila j a u t) = peso (k+(n+10)) (fila k a v t) := by
  obtain ⟨r,b,c⟩:=CertificadoHormigas.distancia n (iterar j u) (iterar k v)
    (3^w*a) (impar ha w) hn
  refine ⟨r,b,fun q => ?_⟩
  dsimp only [fila]
  rw [sumar j (n+10),sumar k (n+10),suma_peso j (n+10),suma_peso k (n+10),(alzar j u _).1,(alzar k v _).1,
    (alzar j u _).2,(alzar k v _).2,hu,hv,←Nat.mul_assoc (3^w),
    Nat.add_left_cancel_iff]
  exact c q

theorem cota_fila {j k a x b : Nat} (h : x≤2^j*a) (hb : b<2^k) :
    fila j a x b ≤ 2^(j+k)*a := by
  have e:=Nat.mul_le_mul_left (2^j*a) (show b+1≤2^k by omega)
  rw [Nat.mul_add,Nat.mul_one] at e
  unfold fila
  rw [←Nat.mul_assoc,Nat.pow_add,Nat.mul_right_comm (2^j) (2^k) a]
  omega

theorem crece (k x : Nat) : iterar k x≤2^k*x := by
  induction k generalizing x with
  | zero => simp [iterar]
  | succ k ih =>
    rw [iterar,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (by unfold T; split <;> omega))

theorem fila_alta {j a p x : Nat} (h : x≤2^j*a) (l : a≤2^p) :
    iterar j x ≤ 2^(j+j+p) := by
  apply Nat.le_trans (crece j x)
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.mul_le_mul_left _ l))

theorem talla {s u v : Nat} (a : u≤2^s) (b : v≤2^s) :
    3^(2*s)*((v:Int)-u).natAbs^5≤32^(2*s) := by
  have h : ((v:Int)-u).natAbs ≤ 2^s := by omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 5))
  rw [Nat.pow_mul 3,←Nat.pow_mul 2,Nat.mul_comm s 5,Nat.pow_mul 2,
    ←Nat.mul_pow,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

#print axioms completa
#print axioms doble
#print axioms talla
end PuenteEscala
