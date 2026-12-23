import CodexBGradoDeLaSalida
import CodexBColocacionEnDieciocho
import CodexBCopiasEnProgresion

/- Codex B · Desde una sola subfamilia se alcanza exactamente
   cada viajero. Se admite pedir una salida arbitrariamente lejana.
   La cota superior de tiempo es uniforme en el destinatario. -/
namespace CodexBAlcanzaCadaViajero
open Salidas (iterar sumar)
open Reinicios (alzar peso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBUnaSalida (corte sigue inicia plazo)
open CodexBRedFuncional (mantiene)
open CodexBSeccionDeLaRed
open CodexBRelojDeMarcas
open CodexBColocacionEnDieciocho (coloca)
open CodexBGradoDeLaSalida (seis)
open CodexBUmbralDeVentanas (despues)
open CodexBCopiasEnProgresion (quita)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x w v z d i j k N B Q : ℕ}
set_option maxHeartbeats 1400000

theorem exacto (p : viajero x) (q : viajero w) (g : iterar j x=ultimo w)
    (h : 45*(N+1)≤j) : ∃ m, N<m ∧ m≤j ∧ sigue^[m] x=w := by
  have a := plazo x
  let s := corte x-1
  have l : s<45 := by unfold s;omega
  have t : iterar (j-s) (ultimo x)=ultimo w := by
    change iterar (j-s) (iterar s x)=_
    rw [←sumar,Nat.add_sub_of_le (by omega : s≤j),g]
  obtain ⟨m,e⟩ := (todas p (j-s)).mp ⟨w,q,t.symm⟩
  have := cotas p m
  refine ⟨m,by omega,by omega,(biyeccion (mantiene p m).1 q).mp ?_⟩
  rw [←avanza p m,e,t]

theorem unidad (q : viajero w) : ultimo w%3≠0 :=
  despues q (by have := seis q;omega : 0<corte w-1)

theorem apunta (a : x%3≠0) (u : z%3≠0) (k B : ℕ) :
    ∃ n i, B<n ∧ B ≤ i ∧ i≤x+3^(k+1)*(B+1)+B+CodexBVentanaTernaria.largo k ∧
      x+3^(k+1)*n=2^i*z := by
  let J := x+3^(k+1)*(B+1)+B
  obtain ⟨d,h,e⟩ := coloca a (CodexBPasoTernario.unidad z u J) k
  rw [←mul_assoc,←pow_add] at e
  have f : J<2^(d+J)*z := by
    have g : d+J<2^(d+J) := Nat.lt_pow_self (by decide)
    have l := Nat.le_mul_of_pos_right (2^(d+J)) (show 0<z by omega)
    omega
  have m : x+3^(k+1)*(B+1)≤2^(d+J)*z := by unfold J at *;omega
  obtain ⟨n,r⟩ := (Nat.modEq_iff_dvd' (show x≤2^(d+J)*z by omega)).mp e.symm
  have c : B<n := by
    by_contra! b
    have v := Nat.mul_le_mul_left (3^(k+1)) b
    rw [Nat.mul_succ] at m
    have : 0<3^(k+1) := by positivity
    omega
  exact ⟨n,d+J,c,by unfold J;omega,by unfold J;omega,by omega⟩

def clase (x b h : ℕ) := {v | ∃ n, v=x+589824*(2^b*3^h*n)}

theorem universal (p : viajero x) (b h B N : ℕ) :
    ∃ D, ∀ w, viajero w → ∃ v∈clase x b h, B<v ∧ viajero v ∧
      ∃ m, N<m ∧ m≤D ∧ sigue^[m] v=w := by
  let d := 16+b
  let k := peso d x+1+h
  let L := B+45*(N+1)
  let a := iterar d x
  refine ⟨d+(a+3^(k+1)*(L+1)+L+CodexBVentanaTernaria.largo k),?_⟩
  intro w q
  have r : a%3≠0 := despues p (by unfold d;omega : 0<d)
  obtain ⟨n,i,t,l,u,e⟩ := apunta r (unidad q) k L
  let v := x+589824*(2^b*3^h*n)
  have f : viajero v := by unfold v viajero;rw [Nat.add_mul_mod_self_left];exact p
  have s : 1≤2^b*3^h := by change 0<2^b*3^h;positivity
  have g : B<v := by
    have := Nat.le_mul_of_pos_left n s
    unfold v;unfold L at t;omega
  have c : iterar (d+i) v=ultimo w := by
    have A : v=x+2^d*(3^(h+2)*n) := by unfold v d;rw [pow_add,pow_add];ring
    have C : 3^peso d x*(3^(h+2)*n)=3^(k+1)*n := by
      rw [←mul_assoc,←pow_add,show peso d x+(h+2)=k+1 by unfold k;omega]
    rw [sumar,A,(alzar _ _ _).1,C]
    change iterar i (a+3^(k+1)*n)=_
    rw [e,quita]
  obtain ⟨m,lm,hm,rw'⟩ := exacto f q c (by unfold L at l;omega : 45*(N+1)≤d+i)
  exact ⟨v,⟨n,rfl⟩,g,f,m,lm,by omega,rw'⟩

end CodexBAlcanzaCadaViajero
#print axioms CodexBAlcanzaCadaViajero.exacto
#print axioms CodexBAlcanzaCadaViajero.unidad
#print axioms CodexBAlcanzaCadaViajero.apunta
#print axioms CodexBAlcanzaCadaViajero.universal
