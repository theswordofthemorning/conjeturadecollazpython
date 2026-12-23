import CodexBDosDestinosObligados

/- Codex B · Dos arcos de potencias de dos cubren exactamente los
   orígenes adicionales. Se certifican juntos los exponentes de cada
   arco frente a todos los primeros y segundos cortes posibles. -/
namespace CodexBArcosDeUnImpar
open CodexBVerificaRodeo (Fila rodeo fila posicion_fila lee)
open CodexBTablaDeRodeos (correcta tabla)
open CodexBVentanaTernaria (largo recorta)
open CodexBPresupuestoDeRodeo (Via)
open CodexBRodeoDeLosCortes (dobla evita libre obstaculo)
open CodexBDosDestinosObligados (u1 d1)
open CodexBColocacionEnDieciocho (coloca)
open CodexBArco (eleva correcto)
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
set_option Elab.async false

def delta (k b : ℕ) := (81460407%largo k+largo k-b%largo k)%largo k
def tope (k b n : ℕ) := min (largo k-1) (delta k b+n-1)
def prueba (k n : ℕ) :=
  tabla.all (fun f=>rodeo tabla f 0 f.b (tope k f.b n))

theorem arco15 : prueba 14 d1=true := by decide +kernel
theorem arco16 : prueba 15 3467545=true := by decide +kernel

theorem origen : 2^81460407 ≡ u1 [MOD 3^18] := by
  rw [Nat.ModEq,←correcto (3^18) 8]
  decide +kernel

attribute [local irreducible] u1 d1 tabla
variable {z y w i n d k j b : ℕ}

theorem mueve (k b : ℕ) :
    2^(delta k b)*2^b ≡ 2^81460407 [MOD 3^(k+1)] := by
  let m := largo k
  have t : 0<m := by unfold m largo;positivity
  have h : b%m≤81460407%m+m := by have := Nat.mod_lt b t;omega
  have g : (delta k b+b)%m=81460407%m := by
    unfold delta
    change (((81460407%m+m-b%m)%m)+b)%m=81460407%m
    rw [Nat.mod_add_mod,←Nat.add_mod_mod,Nat.sub_add_cancel h,Nat.add_mod_right,Nat.mod_mod]
  rw [←pow_add]
  apply (recorta _ k).symm.trans
  rw [show (delta k b+b)%largo k=81460407%largo k from g]
  exact recorta _ _

theorem copia (l : k+1≤18) (e : y ≡ 2^b [MOD 3^(k+1)]) (k0 : i<n) :
    ∃ j≤tope k b n, j≤largo k ∧ 2^j*y ≡ 2^i*u1 [MOD 3^(k+1)] := by
  let j := (i+delta k b)%largo k
  have t : j<largo k := Nat.mod_lt _ (by unfold largo;positivity)
  refine ⟨j,?_,t.le,?_⟩
  · have h : j ≤ i+delta k b := Nat.mod_le _ _
    unfold tope
    omega
  apply (((recorta (i+delta k b) k).mul_right y).trans ?_)
  rw [pow_add 2,mul_assoc]
  exact ((e.mul_left _).trans ((mueve k b).trans
    (origen.of_dvd (pow_dvd_pow 3 l)))).mul_left _

theorem sirve (p : z%3≠0) (f : prueba k n=true) (l : k+1≤18) (a : i<n) :
    ∃ y, y ≡ 2^i*u1 [MOD 3^(k+1)] ∧ Via y z (largo k+largo k) 1 := by
  by_cases h : libre z (largo k)
  · have g := CodexBPasoTernario.unidad u1 (by unfold u1;decide) i
    obtain ⟨j,v,e⟩ := coloca g p k
    exact ⟨_,e,(dobla p h v).amplia (by omega) (by decide)⟩
  obtain ⟨d,r,t,b,g⟩ := obstaculo h
  obtain ⟨u,w,e⟩ := lee correcta g
  have c := List.all_eq_true.mp f u w
  obtain ⟨v,s,_,q,m,x⟩ := evita p b e w r c
  have e1 := (posicion_fila (fila correcta w).1).1
  obtain ⟨j,v1,v2,v3⟩ := copia l (m.of_dvd (pow_dvd_pow 3 (by omega))) a
  exact ⟨_,v3,((dobla s x v1).une q).amplia (by omega) le_rfl⟩

end CodexBArcosDeUnImpar
#print axioms CodexBArcosDeUnImpar.arco15
#print axioms CodexBArcosDeUnImpar.arco16
#print axioms CodexBArcosDeUnImpar.mueve
#print axioms CodexBArcosDeUnImpar.sirve
