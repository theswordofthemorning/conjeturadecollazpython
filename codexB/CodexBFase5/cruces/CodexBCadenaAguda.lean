import CodexBVisitanteBase

/- Codex B · Clasificación de todos los socios que empatan el
   mínimo de dos pares extra en los primeros dieciséis pasos.
   Se reducen a uno con cuatro impares extra, y se recupera la
   cadena completa mediante la valoración ternaria. -/
namespace CodexBCadenaAguda
open Salidas Reinicios CodexBVisitanteBase CodexBDosPares
open CodexBPruebaUnica
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z d j q u : ℕ}

def Aguda (x y j d : ℕ) := 0<y ∧ y<x ∧ iterar d y=iterar j x ∧ pares d y=pares j x+2
def Rama (z y q : ℕ) := ∃ u, z+1=3^q*u ∧ y+1=2^q*u

theorem datos (g : Rama z y q) : iterar q y=z ∧ peso q y=q ∧ y≤z := by
  obtain ⟨b,h,t⟩ := g
  have v := Cimas.subida q y b t
  have a := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by decide : 2≤3) q)
  exact ⟨by omega,peso_lleno ⟨b,t⟩,by omega⟩

theorem origen (g : Rama z y q) (p : 0<z) : 0<y := by
  by_contra! l
  obtain ⟨i,s,e⟩ := g
  rcases q with _|q
  · simp at s e;omega
  rw [pow_succ',mul_assoc] at e
  omega

theorem baja (a : x%589824∈QuinceMenos.pendientes) (v : j≤16) (t : Aguda x y j d) :
    ∃ q z, d=j+6+q ∧ Cuatro x z j ∧ Rama z y q := by
  obtain ⟨_,p,g,r⟩ := t
  obtain ⟨n,h,b,c⟩ := empate a v p g r
  obtain ⟨u,f⟩ := dvd_trans (pow_dvd_pow (2:ℕ) (by omega : n≤n+2)) c
  have e := Cimas.subida n y u f
  refine ⟨n,iterar n y,h,⟨?_,?_⟩,u,e,f⟩
  · rw [←sumar,add_comm n,←h,g]
  have m := Cota.sumaPeso n (j+6) y
  rw [add_comm n (j+6),←h,peso_lleno ⟨u,f⟩] at m
  omega

theorem sube (a : x%589824∈QuinceMenos.pendientes) (v : j≤16)
    (g : Cuatro x z j) (h : Rama z y q) :
    Aguda x y j (j+6+q) := by
  obtain ⟨l,r⟩ := menor a v g
  obtain ⟨e,u,w⟩ := datos h
  have t := CodexBTrazo.cota j x
  refine ⟨origen h l,w.trans_lt r,?_,?_⟩
  · rw [add_comm _ q,sumar q,e,g.1]
  unfold pares
  rw [add_comm (j+6) q,Cota.sumaPeso q,u,e,g.2]
  omega

theorem criterio (a : x%589824∈QuinceMenos.pendientes) (v : j≤16) :
    Aguda x y j d ↔ ∃ q z, d=j+6+q ∧ Cuatro x z j ∧ Rama z y q := by
  refine ⟨baja a v,?_⟩
  rintro ⟨q,z,rfl,g,h⟩
  exact sube a v g h

theorem unico (h : Rama z y q) (g : Rama x y q) : z=x :=
  (datos h).1.symm.trans (datos g).1

theorem posibles (q z : ℕ) : (∃ y, Rama z y q) ↔ 3^q∣z+1 := by
  refine ⟨fun ⟨_,u,t,_⟩=>⟨u,t⟩,?_⟩
  rintro ⟨u,t⟩
  have h : 0<u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at t
    omega
  exact ⟨2^q*u-1,u,t,Nat.sub_add_cancel (by positivity : 0<2^q*u)⟩

theorem muestra : Cuatro 91 71 0 ∧ Aguda 91 71 0 6 ∧ Aguda 91 47 0 7 ∧
    Aguda 91 31 0 8 ∧ ¬3^3∣71+1 := by
  have g : Cuatro 91 71 0 := by unfold Cuatro;decide +kernel
  have v {y q : ℕ} (h : Rama 71 y q) := sube CodexBCuatroImpares.aguda.1 (by decide : 0≤16) g h
  exact ⟨g,v (q:=0) ⟨72,rfl,rfl⟩,v (q:=1) ⟨24,rfl,rfl⟩,v (q:=2) ⟨8,rfl,rfl⟩,by decide⟩

end CodexBCadenaAguda
#print axioms CodexBCadenaAguda.datos
#print axioms CodexBCadenaAguda.baja
#print axioms CodexBCadenaAguda.sube
#print axioms CodexBCadenaAguda.criterio
#print axioms CodexBCadenaAguda.unico
#print axioms CodexBCadenaAguda.posibles
#print axioms CodexBCadenaAguda.muestra
