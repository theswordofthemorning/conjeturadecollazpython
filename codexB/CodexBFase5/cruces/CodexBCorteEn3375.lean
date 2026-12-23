import CodexBTrasladoDeFilas

/- Codex B · Cambiar el último bit de la llegada al 3375
   exigiría el resto 298287, que no es un padre. La misma
   construcción sirve en las ramas de 14 y de 28. -/
namespace CodexBCorteEn3375
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBCortesPorPadre
open CodexBNudoDeV (En)
open CodexBNudoCorto CodexBTextoDeUves CodexBDosExcepciones
open CodexBCertificaMinimo
variable {r s x y z n b : ℕ}

set_option maxRecDepth 60000 in
theorem ausencia : ¬Padre 298287 := by rw [Padre];decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
theorem cambia (p : En 3375 z) (h : iterar n x=V z) (d : n=b+1)
    (l : 1≤peso n x) (k : ℕ) :
    ¬Padre (((iterar n (x+589824*(2^b*3^k))-1)/3)%589824) := by
  obtain ⟨u,g⟩ := Nat.exists_eq_add_of_le l
  have o : Odd ((3:ℕ)^(u+k)) := Odd.pow ⟨1,rfl⟩
  obtain ⟨i,v⟩ := o
  have j : iterar n (x+589824*(2^b*3^k))=V z+3*(294912*(2*i+1)) := by
    rw [show 589824*(2^b*3^k)=2^n*(294912*3^k) by rw [d,pow_succ];ring,
      (alzar _ _ _).1,h,g,pow_add,←v,pow_add]
    ring
  have f := p.2
  rw [j,V,show ((3*z+1+3*(294912*(2*i+1))-1)/3)%589824=298287 by omega]
  exact ausencia

theorem corta (p : Cita r 3375 14 x z) (k : ℕ) :
    Termina (x+589824*(2^13*3^k)) := by
  have i : 1≤peso 14 x := by
    have u := (CodexBIntermedioNecesario.necesario p).1
    rw [CodexBNudoDeV.origen p.1,traslada _ (by decide : 14≤16)];omega
  apply fin_por_resto (cambia p.2.1 p.2.2 rfl i k)
  have f := CodexBAgotaSubfamilia.hereda p.2.1 p.2.2 (by decide : 0<2)
  have g := CodexBDosLecturas.dos_pasos (CodexBNudoDeV.cuatro p.2.1)
  have h : iterar 16 x%4096=3499 := by
    change iterar 16 x=iterar 2 z at f
    have := p.2.1.2
    rw [V] at g;omega
  rw [show 589824*(2^13*3^k)=2^16*(4096*(18*3^k)) by ring,(alzar _ _ _).1,
      mul_left_comm (3^_) 4096,Nat.add_mul_mod_self_left,h]
  decide

theorem impar (h : opuesto (x%589824)) : iterar 14 x%4=3 := by
  have f := (alzar 14 (x%65536) (4*(x/65536))).1
  rw [←mul_assoc,show 2^14*4=65536 by decide,Nat.mod_add_div] at f
  rw [f,mul_left_comm (3^_) 4,Nat.add_mul_mod_self_left]
  unfold opuesto at h
  rw [show x%589824%65536=x%65536 by omega] at h
  rcases h with u|⟨u,_⟩|⟨u,_⟩ <;> rw [u] <;> decide +kernel

theorem larga (p : Nudo r 3375 x z) (q : opuesto r) (k : ℕ) :
    Termina (x+589824*(2^27*3^k)) := by
  have i : 1≤peso 28 x := by
    have := (CodexBPasoVeintiocho.pasos (CodexBCincoPuertas.cinco p.2.1.1) p).1;omega
  have d := cambia p.2.1 p.2.2.2 (b:=27) rfl i k
  intro y n g
  rcases CodexBRutaAbierta.primera g with e|⟨w,v,j,_,a,_⟩
  · exact e.2
  cases w with
  | una m s =>
    have l := impar (x:=x+589824*(2^27*3^k)) (by rw [Nat.add_mul_mod_self_left,p.1.2];exact q)
    exact (CodexBExtremosDeRama.falta14 (by omega) a).elim
  | dos m s =>
    rw [enlace] at a
    rw [a.2.2.2,V,show (3*v+1-1)/3=v by omega,a.2.1.2] at d
    exact (d a.2.1.1).elim

end CodexBCorteEn3375
#print axioms CodexBCorteEn3375.ausencia
#print axioms CodexBCorteEn3375.cambia
#print axioms CodexBCorteEn3375.corta
#print axioms CodexBCorteEn3375.impar
#print axioms CodexBCorteEn3375.larga
