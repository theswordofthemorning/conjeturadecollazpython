/- Cada longitud se realiza en una progresión del mismo padre.
   El origen aún no bajó y la espera se puede prolongar. -/
import TresPasosMas
import ParesEnPie
namespace RamaImpar.Tardia
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
attribute [local irreducible] iterar peso T

theorem tres (s : Nat) : 3^s*3^(s+1)%4=3 := by
  induction s with
  | zero => decide
  | succ s ih =>
    have e : 3^(s+1)*3^(s+1+1)=3^s*3^(s+1)*9 := by
      rw [Nat.pow_succ 3 (s+1),Nat.pow_succ 3 s]
      change 3^s*3*(3^s*3*3)=3^s*(3^s*3)*(3*3)
      ac_rfl
    rw [e]
    omega

theorem elegir (s : Nat) :
    ∃ i, ∀ u, ∃ q, Salida (i+2^(s+2)*u) s q := by
  obtain ⟨i,t,v⟩ := ajustar 21497931 (2^s*3^(s+1)) (3^16) (s+2) (imparTres _)
  refine ⟨i,fun u => ?_⟩
  let n := origen (i+2^(s+2)*u)
  let b := 3^(s+1)+4*(t+3^16*u)
  have c : iterar 21 n+1=2^s*b := by
    unfold n b
    rw [(sitios _).2.2.2,show 43046721=3^16 by decide,Nat.mul_add,
        Nat.mul_left_comm (3^16),Nat.add_right_comm _ _ 1]
    rw [←Nat.add_assoc,show 21497930+1=21497931 by decide,v,Nat.add_assoc,
        ←Nat.mul_add,Nat.pow_add 2 s 2, Nat.mul_assoc (2^s),←Nat.mul_add]
  have a := unos c
  have m : 3^s*b%4=3 := by
    unfold b
    rw [Nat.mul_add,Nat.mul_left_comm (3^s) 4]
    have := tres s
    omega
  have h : iterar (21+s) n%4=2 := by rw [Salidas.sumar]; omega
  exact ⟨iterar (21+s) n/4,⟨b,c⟩,by change iterar (21+s) n=_; omega⟩

theorem mantiene {t s q : Nat} (a : Salida t s q) :
    ∀ j, j≤23+s → origen t≤iterar j (origen t) := by
  intro j l
  have u : ∀ i, i≤21 → origen t≤iterar i (origen t) :=
    firme (H:=21) (n:=9426031) (by unfold EnPie; decide +kernel) t
  by_cases h : j≤21
  · exact u _ h
  by_cases v : j≤21+s
  · rw [show j=21+(j-21) by omega,Salidas.sumar]
    exact Nat.le_trans (u 21 (Nat.le_refl _)) (noBajaRacha a.1 (by omega))
  have p : origen t≤iterar (21+s+1) (origen t) := by
    have z : peso (21+s+1) (origen t)=14+s := by
      rw [(ultimo _ _).2,(divide a.1).1,a.2]
      omega
    have b : 2^(21+s+1)≤3^(14+s) := by
      have := coste s
      rw [show 16+s=14+s+2 by omega,Nat.pow_add 3 (14+s)] at this
      omega
    have g := Vigentes.pendiente (21+s+1) (origen t)
    rw [z] at g
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right _ b) g)
      (Nat.two_pow_pos _)
  rcases show j=21+s+1 ∨ j=21+s+2 by omega with rfl|rfl
  · exact p
  · rw [(ultimo (21+s) _).1,a.2,T,if_pos (by omega)] at p
    rw [(union a).1]
    omega

theorem prolongaSalida {t s q : Nat} (a : Salida t s q) (u : Nat) :
    ∃ q1, Salida (t+2^(s+2)*u) s q1 := by
  have e : origen (t+2^(s+2)*u)=origen t+9*2^(21+s)*(4*u) := by
    unfold origen
    rw [Nat.mul_add (9*2^21),←Nat.add_assoc,Nat.pow_add 2 s 2,Nat.pow_add 2 21 s]
    change _=_+9*(2^21*2^s)*(2^2*u)
    ac_rfl
  obtain ⟨k,b⟩ := a.1
  refine ⟨q+3^(peso (21+s) (origen t)+2)*u,?_,?_⟩
  · rw [e]
    exact ⟨_,rachaEnClase b _⟩
  · rw [e,(alzarNueve _ _ _).1,a.2,Nat.mul_left_comm (3^_) 4]
    omega

theorem adelanta {t s q : Nat} (a : Salida t s q) :
    Adelanto (origen t) (23+s) := by
  refine esperaFirme (n:=origen t) (H:=23+s) (by unfold origen; omega) ?_ (primerEnlace a).1
  intro u
  obtain ⟨q1,b⟩ := prolongaSalida a u
  have e : origen (t+2^(s+2)*u)=origen t+9*2^(23+s)*u := by
    unfold origen
    rw [show 23+s=21+(s+2) by omega,desplazarOrigen,Nat.add_assoc,←Nat.mul_add]
  rw [←e]
  exact mantiene b

theorem padre (t : Nat) : origen t%589824=578671 := by
  unfold origen
  rw [show 9*2^21=589824*32 by decide,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem familia (s : Nat) :
    ∃ i, ∀ u,
      let t := i+2^(s+2)*u
      let n := origen t
      n%589824=578671 ∧ Adelanto n (23+s) ∧
               (∀ h, h<23+s → ¬Directa n h) ∧
               (∀ m j, m<n → Alcanza (23+s) (peso (23+s) n+2) (iterar (23+s) n) m j →
                   9*m=8*n+7 ∧ j=23+s+3) := by
  obtain ⟨i,e⟩ := elegir s
  refine ⟨i,fun u => ?_⟩
  obtain ⟨q,a⟩ := e u
  exact ⟨padre _,adelanta a,fun _ l => antes a l,(primerEnlace a).2⟩

#print axioms elegir
#print axioms mantiene
#print axioms adelanta
#print axioms familia
end RamaImpar.Tardia
